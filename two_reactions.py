#!/usr/bin/env python3
"""At most two reactions, any enzyme pattern, loops and parallel substrates allowed (needs: pip install sympy).
Coordinates (c_a, c_b, u), u = x_1 + c_a.  At any point of a class the Jacobian is J below, with
A = fe+fx+fl+ua+ka, B = ge+gy+gm+ub+kb (ua, ub unbinding, ka, kb catalysis) and th = 1 if both reactions share
their enzyme, th = 0 otherwise.
(1) steady-state stability: the characteristic polynomial l^3+a1 l^2+a2 l+a3 has a1, a3, a1*a2-a3 with positive
    coefficients only, for th = 1 and th = 0;
(2) 2-contraction: for the norm N(z) = max(sum z_i^+, sum z_i^-) the logarithmic norm of the second additive compound
    J2 is at most -min(ua,ub).  It is the maximum of phi.J2.v over the vertices v of the unit ball and the facets
    phi with phi.v = 1; we check that -phi.J2.v is a sum of monomials with coefficients >= 0 that contains ua or ub."""
import sympy as sp, itertools
S = fe,fx,fl,ua,ka,ge,gy,gm,ub,kb = sp.symbols('fe fx fl ua ka ge gy gm ub kb', nonnegative=True); l = sp.Symbol('l')
A = fe+fx+fl+ua+ka; B = ge+gy+gm+ub+kb
for th in (1, 0):
    J = sp.Matrix([[-A,-th*fe,fx],[-th*ge,-B,-gy],[-ka,kb,0]])
    c = sp.Poly((l*sp.eye(3)-J).det(), l).all_coeffs(); assert c[0] == 1
    for name, p in (('a1',c[1]), ('a3',c[3]), ('a1*a2-a3',c[1]*c[2]-c[3])):
        co = sp.Poly(sp.expand(p), *S).coeffs(); print('shared' if th else 'not shared', name, ': terms', len(co), ' smallest coefficient', min(co)); assert min(co) > 0
    pairs = [(0,1),(0,2),(1,2)]; d = lambda i, j: int(i == j)
    J2 = sp.Matrix(3, 3, lambda r, s: (lambda i,j,k,m: J[i,k]*d(j,m)-J[i,m]*d(j,k)-J[j,k]*d(i,m)+J[j,m]*d(i,k))(*pairs[r], *pairs[s]))
    if th: assert J2 == sp.Matrix([[-A-B,-gy,-fx],[kb,-A,-fe],[ka,-ge,-B]])
    phis = [sp.Matrix([p]) for p in itertools.product((0,1), repeat=3) if any(p)]; phis += [-p for p in phis]
    e = [sp.Matrix([d(i,j) for j in range(3)]) for i in range(3)]
    vs = e+[-x for x in e]+[e[i]-e[j] for i in range(3) for j in range(3) if i != j]; n = 0
    # the 12 points are all the vertices of the unit ball: enumerate intersections of three facets
    V = set()
    for t in itertools.combinations(phis, 3):
        M = sp.Matrix.vstack(*t)
        if M.det() != 0:
            x = M.solve(sp.ones(3,1))
            if all((p*x)[0] <= 1 for p in phis): V.add(tuple(x))
    assert V == {tuple(v) for v in vs}
    for v in vs:
        for p in phis:
            if (p*v)[0] == 1:
                q = sp.Poly(sp.expand(-(p*J2*v)[0]), *S); m = dict(q.terms()); n += 1
                assert min(m.values()) > 0
                assert any(k[3] or k[8] for k in m)
    print('shared' if th else 'not shared', ': active (vertex, facet) pairs', n, ' all negative with an unbinding term')
print('OK')
