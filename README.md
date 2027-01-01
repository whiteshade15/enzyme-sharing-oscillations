# When does sharing an enzyme make a reaction cycle oscillate?

Cyrus White (whiteshade15), 1 January 2027

Status tags: **[P]** proved here (proof below, script where a computation is used); **[C]** cited from a source we read; **[S]** cited from an abstract, a reference or a secondary page only.

## 1. Setting and question

A *substrate hypergraph cycle* (Joshi and Nguyen, [arXiv 2611.02523](https://arxiv.org/abs/2611.02523) [C]) is a strongly connected directed graph G whose **nodes are reactions** and whose **edges are substrates**: the edge i→j is produced by reaction i and consumed by reaction j. Parallel edges and loops are allowed; a loop is a cofactor that the same reaction consumes and regenerates. A *transformation cycle* is the case where G is one directed cycle. An *enzyme assignment* σ gives each reaction one enzyme or none. Each reaction v follows one module with mass-action kinetics,

    E_σ(v) + (in-edges of v)  ⇄  C_v  →  E_σ(v) + (out-edges of v),

and the enzyme is omitted for an enzyme-free reaction. The source proves that every positive compatibility class has exactly one positive steady state and that the system is persistent, for every assignment (its Theorem 1.1 [C]); and that all trajectories converge if each enzyme serves at most one reaction (Theorem 1.2 [C]). It also proves that the three-reaction cycle with one enzyme on exactly two reactions has a stable limit cycle for some rates (Theorem 1.3 [C]), which settles cycles with at most three reactions. Its Section 9 asks *which enzyme patterns, on which substrate hypergraphs, force convergence for all rate constants*, and conjectures the answer for transformation cycles (Conjecture 9.1).

**Priority.** Conjecture 9.1 is not ours. It was proved by H. C. Jung ([Zenodo 24761151](https://doi.org/10.5281/zenodo.24761151), first published on 3 December 2026 according to its title page; version 1.0.2 read in full [C]) and, with a Lean proof, by K. Hu ([Zenodo 25580449](https://doi.org/10.5281/zenodo.25580449), 23 December 2026; we read parts of the [manuscript source](https://github.com/FormalChem/FormalChem-Research)). Both obtain an unstable steady state, hence a non-convergent trajectory. Jung also shows that a pair of eigenvalues crosses the imaginary axis transversally in the lifted cycles, and writes that the sign of the first Lyapunov coefficient "and the existence of an orbitally asymptotically stable periodic orbit in every lifted assignment, remain to be determined"; networks with other dual graphs are left as separate cases (Section 5 [C]). Hu writes that "proving a *stable limit cycle* for all m ≥ 4 remains open" [C]. That point, for length at least 4, and the hypergraph question are what we address.

## 2. Results

"Oscillates" means: for some positive rate constants and some positive compatibility class there is a periodic orbit that is hyperbolic and orbitally asymptotically stable within the class. R_E is the set of reactions catalysed by E.

**Theorem A [P, "only if" C].** On a transformation cycle of any length, an assignment oscillates if and only if some enzyme catalyses at least two reactions but not all of them. (Length 3 is Theorem 1.3 of the source; what we add is length 4 and more.)

**Theorem B [P].** Let G be any hypergraph cycle. If there are distinct a, b ∈ R_E and a directed path from a to b with at least one interior node and no interior node in R_E, then the assignment oscillates.

**Theorem C [P].** Let R be a directed cycle of G (possibly a loop), and let r → u₁ → … → u_m → r' be a directed path with r, r' on R (possibly equal) and distinct interior nodes u₁, …, u_m outside R. If E catalyses r' and at least three of the u_i, then the assignment oscillates, whatever the other reactions use.

So the rule "one enzyme on every reaction forces convergence", true on transformation cycles (Proposition 7.4 of the source [C]), can fail on branched hypergraphs. With one enzyme on every reaction, the smallest graphs to which Theorem C applies have four reactions if loops are allowed, and five if not. Theorem C also shows that the condition of Theorem B is not necessary when some reactions do not use E: take 0→4, 4→0, 0→1, 1→2, 2→3, 3→0 with E on 0, 1, 2, 3 only.

**Theorem D [P, using C].** Let G be a hypergraph cycle with n reactions, loops and parallel edges allowed.
1. If n ≥ 3, some enzyme assignment oscillates.
2. If n ≤ 2, then for every assignment and all rates, every trajectory in a positive class converges to the steady state.

So a hypergraph cycle forces convergence for *all* assignments and *all* rates exactly when it has at most two reactions.

**Not settled.** The full list of pairs (G, σ) that oscillate. Theorems B and C are sufficient conditions; we do not know whether another mechanism exists.

## 3. Three core networks [P, interval arithmetic]

| core | substrates (i→j) | reactions using E | others |
|---|---|---|---|
| 1 | 0→1, 1→2, 2→0 | 0, 1 | 2 enzyme-free |
| 2 | 0→1, 1→0, 1→2 | 0, 2 | 1 enzyme-free |
| 3 | 0→0, 0→1, 1→2, 2→3, 3→0 | 0, 1, 2, 3 | none |

In core 2 the product of reaction 2 is not tracked, so its graph is not strongly connected; it is only an auxiliary system.

Core 1 is the network of Proposition 7.3 of the source, with other rate constants; we certify it again. We did not find cores 2 and 3 elsewhere.

**Proposition 1.** Each core has, for some positive rates and some class, a hyperbolic, orbitally asymptotically stable periodic orbit in the positive orthant.

*Proof.* `certify.py` prescribes a positive steady state with all fluxes equal to 1 and uses the free enzyme concentration e₀/s as parameter. In exact rational and interval arithmetic it checks Liu's form of the Hopf conditions at a value s\* (Δ₁, …, Δ_{N−2} positive, Δ_{N−1} vanishing with non-zero derivative, constant coefficient positive), encloses the simple pair ±iω, checks that the other eigenvalues have negative real part, and encloses the first Lyapunov coefficient, which is negative. The derivative of Δ_{N−1} is negative, so the steady state is unstable for s slightly above s\*. The Hopf theorem gives the orbit there. ∎

| core | s\* | ω | first Lyapunov coefficient (up to a positive factor) |
|---|---|---|---|
| 1 | 0.039692668… | 0.14188… | −0.21915… |
| 2 | 0.152346104… | 0.40673… | −0.0089008… |
| 3 | 0.050128537… | 0.31138… | −0.042310… |

## 4. Lifting lemma [P]

Let G be a hypergraph cycle with n nodes, σ an assignment, E an enzyme. Choose a set H of edges ("retained") and a set W of nodes ("slow"); the other nodes are "fast". Assume

- (a) every node has at least one incoming H-edge, and exactly one if it is fast;
- (b) H has no directed cycle made of fast nodes only;
- (c) the graph (V, H) is connected, ignoring directions.

For a node v put π(v) = v if v is slow, and π(v) = π(p) if v is fast and p→v is its H-edge. By (a) and (b), π is well defined with values in W. The **core** is the network with node set W, one substrate π(p)→w for each H-edge p→w with w slow, and with E on w if σ(w) = E, no enzyme on w otherwise.

**Lemma 2.** If the core has, for some positive rates, a hyperbolic orbitally asymptotically stable periodic orbit in the positive orthant (hyperbolic within its class), then (G, σ) oscillates.

*Proof.* Write B_v for the net binding rate and K_v = k_v c_v for the catalytic rate of v. Then c_v' = B_v − K_v, and the substrate s: i→j satisfies x_s' = K_i − B_j.

*Step 1: abundant species.* Let ε > 0. For s ∉ H set x_s = 1/ε + z_s, and for each enzyme a ≠ E set e_a = 1/ε + z_a. We fix the class so that z_a = −Σ_{σ(v)=a} c_v, and z_s is the following affine function of the retained variables. For s: i→j we have (z_s + c_j)' = K_i − K_j. Each H-edge t: p→q gives (x_t + c_q)' = K_p − K_q. Following an undirected H-path between i and j, which exists by (c), K_i − K_j is the derivative of a signed sum Σ ±(x_t + c_{head t}); we choose the class in which z_s = −c_j + Σ ±(x_t + c_{head t}). If s is a loop the sum is empty. If m_v abundant species enter reaction v, take the binding constant k⁺_v = κ_v ε^{m_v}. The forward binding rate becomes

    κ_v · Π_{abundant}(1 + ε z) · e^{[σ(v)=E]} · Π_{t∈H, t→v} x_t ,

polynomial in ε. On this class the state is described by (x_t)_{t∈H} and (c_v), subject to the conservation laws Σ_t λ_t (x_t + c_{head t}) = const for λ in the space Z(H) of signed circulations of H, and by e = e_tot − Σ_{σ(v)=E} c_v. By (c), dim Z(H) = |H| − n + 1, so this leaves 2n − 1 dimensions. That is the dimension of a class of the full network: the 2n rates B_v, K_v enter with one linear relation only, since a combination that changes no species must have B_v = K_v at every node and K_i = B_j along every edge, and G is connected.

*Step 2: the system at ε = 0.* Only the species of H, the C_v and E remain. Give slow nodes the binding, unbinding and catalytic constants of the core. For a fast node f with H-edge t: p→f take κ_f = k⁻_f = k_f = 1/δ and write x_t = δ ξ_f, c_f = δ η_f. Let ē = e if σ(f) = E and ē = 1 otherwise. Then K_f = η_f, B_f = ē ξ_f − η_f and

    δ ξ_f' = K_p − ē ξ_f + η_f ,      δ η_f' = ē ξ_f − 2 η_f .

*Step 3: the fast nodes.* The remaining variables are y = (c_w for w slow; x_t for t∈H with slow head). In the conservation laws, fast nodes enter only with a factor δ: Σ_{head t slow} λ_t(x_t + c_{head t}) + δ Σ_{f fast} λ_{t_f}(ξ_f + η_f) = const, and e = e_tot − Σ_{w slow} c_w − δ Σ_{f fast} η_f (sums over nodes using E). By (a) and (b), the H-edges into fast nodes form a forest, and contracting it turns (V, H) into the core graph. Contracting a forest induces an isomorphism of circulation spaces by restriction to the remaining edges. So at δ = 0 these are exactly the conservation laws of the core. Choosing linear coordinates (u, ℓ) for y, where ℓ are the values of these laws, we eliminate ℓ and e as smooth functions of (u, ξ, η, δ) up to δ = 0, and obtain a slow-fast system in (u; ξ, η) with no constraint left. At δ = 0 the fast equilibrium is, by induction along the forest, η_f = K_p = K_{π(f)}, ξ_f = 2η_f/ē. The fast Jacobian is block triangular in the order of the forest, with diagonal blocks

    [ −ē   1 ]
    [  ē  −2 ] ,    trace −(ē + 2) < 0,   determinant ē > 0,

so the critical manifold is normally hyperbolic and attracting where e > 0. On it K_f = K_{π(f)}, so for an H-edge t: p→w with w slow, x_t' = K_{π(p)} − B_w, and c_w' = B_w − K_w. This is the core.

*Step 4: conclusion.* Near the periodic orbit, a compact set with all variables positive, Fenichel's theorem gives for small δ > 0 an attracting invariant slow manifold whose flow is C¹-close to the core flow. The hyperbolic attracting orbit persists on it, and it is hyperbolic and attracting for the system with ε = 0. Fix such a δ. The right-hand side is polynomial in ε, so the orbit persists, still hyperbolic and attracting, for small ε > 0. There all retained species are positive, and so are the abundant ones, 1/ε + z, because z is bounded near the orbit. ∎

The same argument shows that a hyperbolic steady state of the core with p unstable eigenvalues lifts to one with p unstable eigenvalues. This is the version tested in `lift_check.py`.

*Related methods.* Banaji and coauthors prove that non-degenerate periodic orbits survive several enlargements of a network, such as adding species or splitting reactions (references [7]–[10] of the source, which discusses them in Section 9 [S]). Jung inserts fast modules into a three-reaction cycle and follows the spectrum with a Schur complement [C]. The fast modules of Lemma 2 play the same role. What Lemma 2 adds is the persistence of a whole periodic orbit, and the treatment of branched graphs, which needs the abundant species and the forest and circulation argument.

*External theorems used:* Fenichel's theorem on normally hyperbolic critical manifolds (J. Differential Equations 31, 1979 [S]), persistence of hyperbolic periodic orbits, the Hopf theorem with the formula for the first Lyapunov coefficient, and Liu's criterion (J. Math. Anal. Appl. 182, 1994 [S]). These are textbook statements; we did not re-read the original papers.

## 5. Proofs of the theorems

**Theorem B.** Let a→p₁→…→b be the path, and P its part from p₁ to b. Since G is strongly connected, a shortest path from p₁ back to a closes the edge a→p₁ into a simple directed cycle γ. Note p₁ ∉ R_E, so p₁ ≠ a.

*Case 1: γ contains a node of R_E other than a.* Let c = p₁, and let a', b' be two nodes of R_E on γ, named so that the cyclic order is c, a', b'. Take W = {a', b', c}, and let H be γ plus a tree that reaches every other node from γ. Every node has exactly one incoming H-edge, the only directed cycle of H is γ, which contains slow nodes, and H is connected. The core is a directed 3-cycle with E on a', b' and not on c: core 1.

*Case 2: γ ∩ R_E = {a}.* Then b ∉ γ. Let q be the last node of P on γ (it exists, because p₁ is on γ); q ∉ R_E, so q ≠ a. Let H be γ, the part of P from q to b, and a tree that reaches the remaining nodes. Again every node has exactly one incoming H-edge and γ is the only directed cycle. Take W = {a, q, b}. Tracing back gives the core edges a→q, q→a, q→b, with E on a and b: core 2.

Proposition 1 and Lemma 2 finish both cases. ∎

**Theorem C.** Let H be R, the path, and a tree that reaches the remaining nodes. Every node has one incoming H-edge except r', which has two. Let v₁, v₂, v₃ be three of the u_i that use E, in the order of the path, and W = {r', v₁, v₂, v₃}. A directed cycle of H avoiding r' would lie in R minus r', in the interior of the path or in the tree, which is impossible, so (b) holds. Every other node of R traces back to r'; each fast u_i traces back to the last v_j before it, or to r' if there is none. The core edges are r'→r' (from R), r'→v₁, v₁→v₂, v₂→v₃, v₃→r', with E everywhere: core 3. ∎

**Theorem A.** If E catalyses at least two but not all reactions of a directed cycle, go round the cycle from a node outside R_E. The last R_E node before it and the first one after it are distinct, and the path between them satisfies Theorem B. Conversely, if no enzyme is shared, Theorem 1.2 of the source gives convergence [C]; if one enzyme serves all reactions, Proposition 7.4 does [C]. ∎

**Theorem D.1.** Let n ≥ 3. We claim that some node c has an in-neighbour a and an out-neighbour b with a, b, c distinct. Otherwise, for every node c, all in-neighbours and out-neighbours other than c itself coincide with a single node f(c) (both sets are non-empty by strong connectivity). Then {c, f(c)} has no edge to another node, because f(f(c)) = c, so n ≤ 2, a contradiction. Put E on a and b only, and leave the other reactions enzyme-free. The path a→c→b satisfies Theorem B. ∎

**Theorem D.2.** If n = 1, every substrate is a loop, x_s + c is constant for each of them, and c' is a strictly decreasing function of c, so c converges. (This is also a case of Theorem 1.2 of the source.)

Let n = 2. With distinct or absent enzymes the result is Theorem 1.2 of the source, and a shared enzyme on a plain 2-cycle is its Proposition 7.4; the case of a shared enzyme with loops or parallel edges is what we add. The proof below covers all cases. Call the reactions a and b. Let x_i be the substrates b→a, y_j the substrates a→b, ℓ the loops at a and m the loops at b. In a class, each ℓ + c_a and each m + c_b is constant, and with u = x₁ + c_a we have x_i = u − c_a + const and y_j = const − u − c_b. The free enzymes are functions of c_a and c_b. So (c_a, c_b, u) are coordinates, in which the closed class Ω is a compact convex set, positively invariant. Let F and G be the forward binding rates of a and b, and write f_e, g_e for their derivatives in the free enzyme used (0 if none), f_x = Σ ∂F/∂x_i, f_ℓ = Σ ∂F/∂ℓ, g_y = Σ ∂G/∂y_j, g_m = Σ ∂G/∂m. All are ≥ 0 on Ω. Put θ = 1 if the two reactions share their enzyme and θ = 0 otherwise. The Jacobian is

        [ −A     −θf_e   f_x ]
    J = [ −θg_e  −B     −g_y ] ,   A = f_e + f_x + f_ℓ + k⁻_a + k_a ,  B = g_e + g_y + g_m + k⁻_b + k_b ,
        [ −k_a    k_b     0  ]

since u' = k_b c_b − k_a c_a. Its second additive compound, in the basis c_a∧c_b, c_a∧u, c_b∧u, is

             [ −(A+B)  −g_y   −f_x  ]
    J^[2] =  [  k_b     −A    −θf_e ] .
             [  k_a    −θg_e   −B   ]

Use on R³ the norm N(z) = max(Σ z_i⁺, Σ z_i⁻). Its unit ball is a polytope with the 12 vertices ±e_i, ±(e_i − e_j), cut out by the 14 inequalities φ·z ≤ 1, where φ ≠ 0 has all entries in {0, 1} or all in {0, −1}. The logarithmic norm μ(J^[2]) is the maximum of φ·J^[2]v over the vertices v and the φ with φ·v = 1. There are 48 such pairs, 24 up to sign, and for each one φ·J^[2]v is minus a sum of non-negative terms that contains k⁻_a or k⁻_b. For instance,

- v = e₁, φ = (1,1,1): −(A+B) + k_a + k_b;
- v = e₁ − e₂, φ = (1,0,1): −(A+B) + g_y + k_a + θg_e;
- v = e₂ − e₃, φ = (1,1,0): −g_y + f_x − A + θf_e;
- v = e₂ − e₃, φ = (0,0,−1): θg_e − B.

`two_reactions.py` checks all of them symbolically. Hence μ(J^[2]) ≤ −min(k⁻_a, k⁻_b) < 0 on Ω. By a theorem of Li and Muldowney (Rocky Mountain J. Math. 25, 1995 [S]; stated as Theorem 12 in Wu, Kanevskiy and Margaliot, [arXiv 2008.10321](https://arxiv.org/abs/2008.10321) [C]), if the vector field is C¹ (here it is polynomial) and μ(J^[2]) < 0, for a logarithmic norm μ, on a compact convex invariant set that contains a unique equilibrium, every solution in the set converges to it. By Theorem 1.1 of the source [C], the closed class has exactly one steady state, the positive one. ∎

*Remark.* J is moreover Hurwitz at every positive point: its characteristic polynomial λ³ + a₁λ² + a₂λ + a₃ satisfies a₁ > 0, a₃ > 0 and a₁a₂ > a₃ (same script, and `two_hurwitz` in Lean when θ = 1).

## 6. Programs

| file | what it does | result |
|---|---|---|
| `certify.py` | exact and interval certificates for Proposition 1 (`pip install python-flint`) | `certify.out` |
| `two_reactions.py` | symbolic check of the 48 inequalities and of the remark in D.2 (`pip install sympy`) | `two_reactions.out` |
| `lift_check.py` | numerical test of Lemma 2 and of the constructions in Section 5, on random graphs and on all 4-cycles (`pip install numpy`, seed 1) | `lift_check.out` |

`lift_check.py` is a floating-point test, not part of the proof. With δ = ε = 10⁻⁵ it builds explicit rates of the full network for 148 random pairs (G, σ) with 3 to 7 reactions; each has exactly two eigenvalues with positive real part, equal to those of the core within 2·10⁻⁴. The 11 partially shared assignments of the 4-cycle are all unstable.

### What Lean checks

`Cycles.lean` (Lean 4.33.0, Mathlib v4.33.0, only the three standard axioms, no `sorry`; log in `lean-check.out`) contains:

- `core_of_excursion`: in any strongly connected graph (the vertex set may even be infinite), a path as in Theorem B gives a skeleton with exactly one retained edge into every node and three slow nodes forming core 1 or core 2. The Lean proof uses a slightly different tree from the text (it first explores the nodes reachable without leaving from R_E).
- `exists_assignment`: with at least three reactions some assignment has such a skeleton (graph part of Theorem D.1).
- `two_charpoly`, `two_hurwitz`: the characteristic polynomial in the remark after Theorem D.2 (θ = 1), and the fact that its roots have negative real part. The derivation of J from the kinetics is not formalised.
- `fast_block`: trace and determinant of the fast block of Lemma 2.

Conditions (b) and (c) of Section 4 are not stated literally in Lean; they follow from the clauses saying that every parent orbit meets the three slow nodes and in which order.

Lean does **not** check the reduction of Theorem A to Theorem B, Lemma 2 itself (Fenichel's theorem, the two limits, the conservation laws), Proposition 1 (interval arithmetic), Theorem C or the convergence proof of Theorem D.2. The lifting lemma is out of reach here because the invariant-manifold and periodic-orbit persistence theorems would have to be formalised first.

## 7. Most fragile points and dependencies

- **Most fragile:** Lemma 2, in particular the identification of the conservation laws in Steps 1 and 3 and the order of the limits (first δ → 0 with ε = 0, then ε → 0 with δ fixed). If it fails, Theorems A, B, C and D.1 fall.
- Proposition 1 depends on `certify.py`. Cores 1 to 3 are independent of one another: core 1 alone gives Theorem A.
- "Only if" in Theorem A depends on Theorem 1.2 and Proposition 7.4 of a preprint; D.2 depends on its Theorem 1.1 and on the theorem of Li and Muldowney.
- **What would change our mind:** an assignment covered by Theorem B for which convergence holds at all rates, or a full network built as in Section 4 whose unstable eigenvalues do not approach those of the core.
- The oscillations are proved for extreme rate constants (ratios of order 1/δ and 1/ε). Nothing here says that they occur at physiological values.

## 8. Prior-art search (1 January 2027)

Queries on the statement of Conjecture 9.1, "enzyme sharing", "substrate hypergraph", "stable limit cycle", single-enzyme oscillation and arXiv number 2611.02523, in: web search, arXiv, OpenAlex, DataCite (Zenodo records, including other versions by Jung and Hu), GitHub (code, repositories, pull requests, issues), hexagonmath.org, isitsolved.com, and the public repositories blakestone-x/math, FlareZ123/sniper, Infinilux/xiaoti-kuangzuo and jacksundaynature/discrete-notes. We found no statement of Theorems B, C or D, and no proof of a stable limit cycle for all lengths. Closest other work: C. H. Park on contiguous enzyme arcs ([24916703](https://doi.org/10.5281/zenodo.24916703)) and on branching under rapid equilibrium ([25202566](https://doi.org/10.5281/zenodo.25202566)), M. Mislan on attracting oscillations in sequential multisite phosphorylation ([23438809](https://doi.org/10.5281/zenodo.23438809)); D. Carlson on horseshoes, hence infinitely many periodic orbits, in multisite phosphorylation with at least three sites ([25775147](https://doi.org/10.5281/zenodo.25775147)), and S. Kaneko on which sharing patterns allow several steady states ([25777512](https://doi.org/10.5281/zenodo.25777512)); abstracts only [S]. The search was repeated on the same day, around publication. One page that it returned, on research.draconitic.com, was seen only in a screenshot of its top part: it is a catalogue entry for the source article, with its authors, date and abstract. An empty search does not prove novelty.

AI tools were used for the search, the proofs, the computations and the writing. Two separate AI reviewers, working with their own programs, checked the note before publication. They recomputed the three cores with another method, integrated several full lifted networks to a stable periodic orbit, found a wrong side remark, now removed, and supplied the idea of the proof of D.2 and the weaker hypothesis of Theorem C. No human specialist has reviewed it.
