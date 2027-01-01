#!/usr/bin/env python3
"""Exact / interval certificates for the three core networks (needs: pip install python-flint).

Each core is an HMM network given by reactions 0..n-1, substrates (i,j) = "produced by i, consumed by j",
and the set of reactions catalysed by the shared enzyme E.  The steady state is prescribed (all fluxes = 1),
k_v = 1/c_v, k_v^- = b/c_v, k_v^+ = (1+b)/(product of tail concentrations), b = 1/10.
Hopf parameter: s > 0, the free enzyme at steady state is e0/s (s = 1 is the tabulated value; small s = much enzyme).
Checks, for each core:  (1) at s = 1 the steady state is unstable (Routh-Hurwitz, exact);
(2) Liu's Hopf criterion at s* (interval arithmetic);  (3) first Lyapunov coefficient < 0.
"""
import sys
from flint import fmpq, fmpq_mat, fmpq_poly, arb, acb, arb_mat, acb_mat, acb_poly, arb_poly, ctx
ctx.prec = 400
q = lambda s: fmpq(*[int(t) for t in s.split('/')]) if '/' in s else fmpq(int(s))
def network(n, edges, A):
    ns = len(edges); sp = ns + 1 + n
    S = [[0]*(3*n) for _ in range(sp)]; T = []
    for v in range(n):
        t = [k for k,(i,j) in enumerate(edges) if j == v]; h = [k for k,(i,j) in enumerate(edges) if i == v]
        if v in A: t = t+[ns]; h = h+[ns]
        C = ns+1+v
        for x in t: S[x][3*v] -= 1; S[x][3*v+1] += 1
        for x in h: S[x][3*v+2] += 1
        S[C][3*v] += 1; S[C][3*v+1] -= 1; S[C][3*v+2] -= 1
        T += [t, [C], [C]]
    return S, T, sp
def coords(S, sp, m):
    """S = Q R with Q a column basis of S"""
    cols = []; r = 0
    for j in range(m):
        M = fmpq_mat(sp, len(cols)+1, [S[i][c] for i in range(sp) for c in cols+[j]])
        if M.rank() > r: r += 1; cols.append(j)
    Q = fmpq_mat(sp, r, [S[i][c] for i in range(sp) for c in cols]); QT = Q.transpose()
    R = (QT*Q).inv()*QT*fmpq_mat(sp, m, [x for row in S for x in row])
    assert Q*R == fmpq_mat(sp, m, [x for row in S for x in row])
    return Q, R, r
def hurwitz(a):           # a[0]=1,...,a[N] descending; list of leading minors (works for fmpq, arb)
    N = len(a)-1; z = a[0]*0
    f = lambda i: a[i] if 0 <= i <= N else z
    out = []
    for k in range(1, N+1):
        M = [[f(2*j-i+1) for j in range(k)] for i in range(k)]
        out.append((fmpq_mat if isinstance(a[0], fmpq) else arb_mat)(k, k, [x for r in M for x in r]).det())
    return out
B = fmpq(1,10)
def run(name, n, edges, A, conc, s_unst, bracket):
    print('==', name)
    S, T, sp = network(n, edges, A); m = 3*n; ns = len(edges); u = [q(t) for t in conc]; assert len(u) == sp
    Q, R, N = coords(S, sp, m); print('   species', sp, ' dimension of the class', N)
    def jac(s):
        v = [x for _ in range(n) for x in (1+B, B, fmpq(1))]
        L = fmpq_mat(m, sp, [v[r]*sum(1 for t in T[r] if t == x)/u[x]*(s if x == ns else 1) for r in range(m) for x in range(sp)])
        return R*L*Q
    # steady state: every flux balance is satisfied since binding 1+s, unbinding s, catalysis 1
    assert all(sum(S[i][3*v]*(1+B)+S[i][3*v+1]*B+S[i][3*v+2] for v in range(n)) == 0 for i in range(sp))
    desc = lambda p: [p[N-i] for i in range(N+1)]
    a = desc(jac(s_unst).charpoly()); H = hurwitz(a)
    routh = [fmpq(1), H[0]] + [H[i]/H[i-1] for i in range(1, N)]
    sg = ['+' if x > 0 else '-' for x in routh]; ch = sum(sg[i] != sg[i+1] for i in range(N))
    print('   s =', s_unst, ' Routh signs', ''.join(sg), ' -> eigenvalues with positive real part:', ch); assert ch == 2
    # coefficients as polynomials in s by interpolation (degree <= N), one check point more
    pts = [fmpq(k) for k in range(N+1)]; V = fmpq_mat(N+1, N+1, [p**j for p in pts for j in range(N+1)]).inv()
    vals = [desc(jac(p).charpoly()) for p in pts]
    co = [fmpq_poly([ (V*fmpq_mat(N+1,1,[vals[k][i] for k in range(N+1)]))[j,0] for j in range(N+1)]) for i in range(N+1)]
    assert [c(fmpq(97,7)) for c in co] == desc(jac(fmpq(97,7)).charpoly())
    D = lambda s: hurwitz([c(s) for c in co])
    lo, hi = bracket; assert D(lo)[N-2] > 0 > D(hi)[N-2]
    for _ in range(230):
        mid = (lo+hi)/2
        if D(mid)[N-2] > 0: lo = mid
        else: hi = mid
    sb = arb((lo+hi)/2, abs(hi-lo)); print('   s* =', sb.str(20))
    ai = [arb_poly([arb(x) for x in c.coeffs()] or [0])(sb) for c in co]; Hi = hurwitz(ai)
    assert all(Hi[k] > 0 for k in range(N) if k not in (N-2, N-1)) and ai[N] > 0 and all(x > 0 for x in ai)
    # derivative of Delta_{N-1}: exact polynomial by interpolation
    deg = N*(N-1); P2 = [fmpq(k, 3) for k in range(deg+1)]
    V2 = fmpq_mat(deg+1, deg+1, [p**j for p in P2 for j in range(deg+1)])
    dp = V2.solve(fmpq_mat(deg+1, 1, [D(p)[N-2] for p in P2])); dpoly = fmpq_poly([dp[i,0] for i in range(deg+1)])
    assert dpoly(fmpq(55,13)) == D(fmpq(55,13))[N-2]
    der = arb_poly([arb(x) for x in dpoly.derivative().coeffs()])(sb); assert der < 0
    print('   Liu criterion: Delta_1..Delta_%d > 0, a_N > 0, Delta_%d(s*) = 0, derivative = %s' % (N-2, N-1, der.str(6)))
    # eigenvalue i*omega
    roots = acb_poly([acb(x) for x in reversed(ai)]).roots(tol=arb(10)**-60)
    im = [r for r in roots if r.real.contains(0) and r.imag > 0]; assert len(im) == 1
    w = im[0].imag; print('   omega =', w.str(15), ' other real parts:', sorted(round(float(r.real.mid()),4) for r in roots if not r.real.contains(0)))
    assert all(r.real < 0 for r in roots if not r.real.contains(0))
    v = [x for _ in range(n) for x in (1+arb(B), arb(B), arb(1))]; ua = [arb(x) for x in u]; ua[ns] = ua[ns]/sb
    Qa = acb_mat(sp, N, [acb(arb(Q[i,j])) for i in range(sp) for j in range(N)]); Ra = acb_mat(N, m, [acb(arb(R[i,j])) for i in range(N) for j in range(m)])
    L = acb_mat(m, sp, [acb(v[r]*sum(1 for t in T[r] if t == x)/ua[x]) for r in range(m) for x in range(sp)]); Am = Ra*L*Qa
    def null(M):          # one-dimensional kernel, first component normalised to 1
        for k in range(N):
            try:
                rows = [i for i in range(N) if i != k]
                X = acb_mat(N-1, N-1, [M[i,j] for i in rows for j in range(1,N)]).solve(acb_mat(N-1, 1, [-M[i,0] for i in rows]))
                return acb_mat(N, 1, [acb(1)]+[X[i,0] for i in range(N-1)])
            except ZeroDivisionError: pass
        raise RuntimeError
    I = acb_mat(N, N, [acb(int(i==j)) for i in range(N) for j in range(N)]); iw = acb(0, w)
    Z = Am-I*iw; qv = null(Z); pv = null(Z.transpose())
    lift = lambda y: [ (Qa*y)[i,0]/acb(ua[i]) for i in range(sp)]
    def form(*ys):        # symmetric multilinear part of the vector field
        from itertools import permutations
        ls = [lift(y) for y in ys]; d = len(ys); out = []
        for r in range(m):
            tot = acb(0)
            for idx in permutations(range(len(T[r])), d):
                t = acb(1)
                for l, i in zip(ls, idx): t *= l[T[r][i]]
                tot += t
            out.append(tot*acb(v[r]))
        return Ra*acb_mat(m, 1, out)
    conj = lambda y: acb_mat(N, 1, [y[i,0].conjugate() for i in range(N)])
    qb = conj(qv); dot = lambda y: (pv.transpose()*y)[0,0]
    h11 = Am.solve(form(qv, qb)); h20 = (I*(iw*2)-Am).solve(form(qv, qv))
    l1 = (dot(form(qv, qv, qb)) - 2*dot(form(qv, h11)) + dot(form(qb, h20)))/dot(qv)/(2*w)
    print('   first Lyapunov coefficient (up to a positive factor):', l1.real.str(12)); assert l1.real < 0
    print('   OK: supercritical Hopf bifurcation, stable limit cycle for s slightly above s*')
CORES = [
 # name, n, edges (i,j), reactions catalysed by E, concentrations [substrates in the order of edges, e, c_0..c_{n-1}], s, bracket
 ('core 1: 3-cycle, E on two reactions, third one enzyme-free', 3, [(0,1),(1,2),(2,0)], [0,1],
   '50 10 1/2 1/20 20 1/2 10', '1', ('1/1000','1')),
 ('core 2: reaction 1 (free) returns X to 0 and feeds 2; E on 0 and 2', 3, [(0,1),(1,0),(1,2)], [0,2],
   '5 20 1/10 1/10 1/20 2 20', '1', ('1/1000','1')),
 ('core 3: 4-cycle, the same enzyme on ALL reactions, one recycled cofactor', 4, [(0,0),(0,1),(1,2),(2,3),(3,0)], [0,1,2,3],
   '1/200 1/200 1/2 20 1/2 1/200 1/2 20 1 1/100', '1', ('1/1000','1')),
]
if __name__ == '__main__':
    for name, n, ed, A, conc, s, br in CORES: run(name, n, ed, A, conc.split(), q(s), tuple(map(q, br)))
