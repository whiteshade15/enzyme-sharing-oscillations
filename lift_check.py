#!/usr/bin/env python3
"""End-to-end numerical check of the reduction (Lemma 2): for a digraph G (nodes = reactions, edges = substrates) and an
enzyme assignment, build the skeleton H, the slow set W and explicit positive rates + steady state of the FULL network with
parameters delta (fast modules) and eps (abundant species), then compare the unstable eigenvalues (real part > 1e-3) with those of the core."""
import numpy as np, itertools, random, sys
from collections import deque
CONC = {1: ([(0,1),(1,2),(2,0)], [0,1],   [50,10,.5], .05, [20,.5,10]),
        2: ([(0,1),(1,0),(1,2)], [0,2],   [5,20,.1], .1, [.05,2,20]),
        3: ([(0,0),(0,1),(1,2),(2,3),(3,0)], [0,1,2,3], [.005,.005,.5,20,.5], .005, [.5,20,1,.01])}
B = .1
def jac(n, edges, sigma, x, e, c, b):
    enz = sorted(set(sigma)-{0}); ns = len(edges); sp = ns+len(enz)+n; pos = {a: ns+k for k,a in enumerate(enz)}
    u = np.r_[x, [e[a] for a in enz], c]; J = np.zeros((sp, sp))
    for v in range(n):
        t = [k for k,(i,j) in enumerate(edges) if j == v]; h = [k for k,(i,j) in enumerate(edges) if i == v]
        if sigma[v]: t = t+[pos[sigma[v]]]; h = h+[pos[sigma[v]]]
        C = ns+len(enz)+v
        net = np.zeros(sp); net[C] += 1; net[t] -= 1          # binding minus unbinding (t has distinct entries)
        g = np.zeros(sp); g[t] += (1+b[v])/u[t]; g[C] -= b[v]/c[v]; J += np.outer(net, g)
        cat = np.zeros(sp); cat[C] -= 1; cat[h] += 1
        g = np.zeros(sp); g[C] = 1/c[v]; J += np.outer(cat, g)
    return J
def bfs(n, edges, start, allowed, first=None):
    """shortest path tree from start through allowed nodes: dict node -> (edge index)"""
    par = {start: None}; dq = deque([start])
    while dq:
        u = dq.popleft()
        for k,(i,j) in enumerate(edges):
            if i == u and j not in par and (allowed(j)): par[j] = k; dq.append(j)
    return par
def path(edges, par, t):
    p = []
    while par[t] is not None: p.append(par[t]); t = edges[par[t]][0]
    return p[::-1]
def skeleton(n, edges, sigma):
    """returns (core number, H edge list, slow nodes in core order) or None"""
    for E in sorted(set(sigma)-{0}):
        A = {v for v in range(n) if sigma[v] == E}
        if len(A) < 2: continue
        for a in A:
            for k0,(i,p1) in enumerate(edges):
                if i != a or p1 in A: continue
                par = bfs(n, edges, p1, lambda v: True); back = path(edges, par, a); gam = [k0]+back   # simple cycle a->p1->..->a
                nodes = [edges[k][0] for k in gam]
                inA = [v for v in nodes if v in A]
                if len(inA) >= 2:                       # case 1
                    c = nodes[1]; l = [v for v in nodes[1:]+nodes[:1] if v in A]; return 1, gam, [l[0], l[1], c]
                # case 2: excursion from p1 through non-A nodes to b in A, b != a
                par2 = {p1: None}; dq = deque([p1]); hit = None
                while dq and hit is None:
                    u = dq.popleft()
                    for k,(s,t) in enumerate(edges):
                        if s == u and t not in par2:
                            if t in A:
                                if t != a: par2[t] = k; hit = t; break
                            else: par2[t] = k; dq.append(t)
                if hit is None: continue
                P = path(edges, par2, hit); last = max([0]+[m+1 for m,k in enumerate(P) if edges[k][1] in nodes])
                q = p1 if last == 0 else edges[P[last-1]][1]
                return 2, gam+P[last:], [a, q, hit]
        if len(A) >= 4:                                 # Theorem C: directed cycle + ear, E on its end and on >= 3 interior nodes
            r = ear(n, edges, A)
            if r: return (3,)+r
    return None
def simple_cycles(n, edges):
    out = []
    def go(start, u, used, es):
        for k,(i,j) in enumerate(edges):
            if i == u:
                if j == start: out.append(es+[k])
                elif j > start and j not in used: go(start, j, used|{j}, es+[k])
    for s in range(n): go(s, s, {s}, [])
    return out
def ear(n, edges, A):
    for R in simple_cycles(n, edges):
        nod = {edges[k][0] for k in R}
        def go(u, used, es):
            for k,(i,j) in enumerate(edges):
                if i == u and k not in R:
                    if j in nod and j in A and len({edges[m][1] for m in es} & A) >= 3: return es+[k]
                    if j not in nod and j not in used:
                        z = go(j, used|{j}, es+[k])
                        if z: return z
            return None
        for r in nod:
            z = go(r, set(), [])
            if z: inn = [edges[k][1] for k in z[:-1] if edges[k][1] in A]; return R+z, [edges[z[-1]][1]]+inn[:3]
    return None
def lift(n, edges, sigma, sk, delta, eps):
    num, H, W = sk; ced, cA, cx, ce, cc = CONC[num]; H = list(H)
    reached = {edges[k][1] for k in H}
    while len(reached) < n:
        for k,(i,j) in enumerate(edges):
            if i in reached and j not in reached: H.append(k); reached.add(j)
    inH = {v: [k for k in H if edges[k][1] == v] for v in range(n)}
    x = np.full(len(edges), 1/eps); c = np.full(n, delta); b = np.full(n, B)
    e = {a: 1/eps for a in set(sigma)-{0}}; e[sigma[W[0]]] = ce
    assert sigma[W[0]] == sigma[W[[i for i in cA if i][0]]]
    def src(k):
        v = edges[k][0]
        while v not in W: v = edges[inH[v][0]][0]
        return W.index(v)
    for v in range(n):
        if v in W:
            w = W.index(v); c[v] = cc[w]; ks = {src(k): k for k in inH[v]}
            want = {i: m for m,(i,j) in enumerate(ced) if j == w}; assert set(ks) == set(want), (ks, want)
            for s,k in ks.items(): x[k] = cx[want[s]]
        else: assert len(inH[v]) == 1; x[inH[v][0]] = delta
    ev = lambda J: sorted([z for z in np.linalg.eigvals(J) if z.real > 1e-3], key=lambda z: z.imag)
    core = ev(jac(len(W), ced, [1 if i in cA else 0 for i in range(len(W))], cx, {1: ce}, cc, np.full(len(W), B)))
    full = ev(jac(n, edges, sigma, x, e, c, b)); return core, full
def strong(n, ed): return all(len(bfs(n, ed, s, lambda v: True)) == n for s in range(n))
if __name__ == '__main__':
    random.seed(1); cnt = {}; worst = {1:0, 2:0, 3:0}; tot = 0
    for n in (3,4,5,6,7):
        for _ in range({3:60,4:250,5:400,6:400,7:400}[n]):
            ed = [(i,j) for i in range(n) for j in range(n) if random.random() < (.25 if i == j else 1.6/n)]
            if random.random() < .3 and ed: ed.append(random.choice(ed))          # parallel edges
            if not ed or not strong(n, ed): continue
            sig = [1]*n if random.random() < .3 else [random.choice([0,1,1,2,2,3]) for _ in range(n)]
            sk = skeleton(n, ed, sig)
            if sk is None: continue
            core, full = lift(n, ed, sig, sk, 1e-5, 1e-5); tot += 1
            ok = len(full) == len(core) == 2; err = max(abs(p-q) for p,q in zip(core, full)) if ok else 9
            worst[sk[0]] = max(worst[sk[0]], err); cnt[sk[0], ok] = cnt.get((sk[0], ok), 0)+1
            if not ok: print('FAIL', n, ed, sig, sk, core, full)
    print('instances', tot, ' (core, success):', cnt); print('largest eigenvalue error per core', worst)
    # Theorem C with E on some reactions only, and no path as in Theorem B
    ed = [(0,4),(4,0),(0,1),(1,2),(2,3),(3,0)]; sig = [1,1,1,1,0]; sk = skeleton(5, ed, sig); core, full = lift(5, ed, sig, sk, 1e-5, 1e-5)
    print('example after Theorem C: core', sk[0], ' unstable eigenvalues', np.round(full, 4)); assert sk[0] == 3 and len(full) == 2
    # all 4-reaction transformation cycles
    ed = [(0,1),(1,2),(2,3),(3,0)]; seen = set(); good = 0
    for s in itertools.product(range(5), repeat=4):
        m = {0:0}; key = min(tuple((m:={0:0}) and [m.setdefault(t, len(m)) for t in s[r:]+s[:r]]) for r in range(4))
        if key in seen: continue
        seen.add(key); part = any(2 <= key.count(a) < 4 for a in range(1,5)); sk = skeleton(4, ed, list(key)); assert (sk is not None) == part
        if part: core, full = lift(4, ed, list(key), sk, 1e-5, 1e-5); assert len(full) == 2; good += 1
    print('4-cycles: patterns', len(seen), ' partially shared and unstable', good)
