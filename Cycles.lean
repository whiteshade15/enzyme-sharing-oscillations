import Mathlib.Tactic
import Mathlib.Logic.Relation

/-! Combinatorial and algebraic steps of "When does sharing an enzyme make a reaction cycle oscillate?".
`r i j` : some substrate is produced by reaction `i` and consumed by reaction `j`.
`A v`   : reaction `v` is catalysed by the enzyme E. -/
namespace SharedEnzyme
open Relation Function

variable {V : Type*}

/-- Strong connectivity. -/
def Strong (r : V → V → Prop) : Prop := ∀ u v, ReflTransGen r u v

/-- `w` is the first element of `W` met on `v, par v, par (par v), ...`: the slow producer `π(v)`. -/
def Hit (par : V → V) (W : V → Prop) (v w : V) : Prop :=
  ∃ k, par^[k] v = w ∧ W w ∧ ∀ j < k, ¬ W (par^[j] v)

/-- If the orbit of `v` meets `W`, there is a first hit. -/
theorem hit_exists (par : V → V) (W : V → Prop) (v : V) (h : ∃ k, W (par^[k] v)) :
    ∃ w, Hit par W v w := by
  classical
  exact ⟨_, Nat.find h, rfl, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

/-- Excursion: a path from `a` to `b` with non-empty interior avoiding `A`. -/
def Excursion (r : V → V → Prop) (A : V → Prop) (a b : V) : Prop :=
  ∃ p, r a p ∧ ¬ A p ∧ ReflTransGen (fun x y => r x y ∧ ¬ A x) p b

/-- Length-indexed paths, used to choose parents closer to the root. -/
inductive Path (r : V → V → Prop) (p : V) : ℕ → V → Prop
  | zero : Path r p 0 p
  | succ {n u v} : Path r p n u → r u v → Path r p (n+1) v

theorem path_of_rtg {r : V → V → Prop} {p v : V} (h : ReflTransGen r p v) : ∃ n, Path r p n v := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | tail _ h2 ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, .succ hn h2⟩

/-- A parent function: every node gets one incoming edge, every orbit reaches `p`, `par p = a`, and the nodes
reachable through non-`A` nodes get non-`A` parents of the same kind. -/
theorem exists_parent (r : V → V → Prop) (A : V → Prop) (hs : Strong r) (a p : V) (hap : r a p) :
    ∃ par : V → V, (∀ v, r (par v) v) ∧ par p = a ∧ (∀ v, ∃ k, par^[k] v = p) ∧
      ∀ v, v ≠ p → ReflTransGen (fun x y => r x y ∧ ¬ A x) p v →
        ReflTransGen (fun x y => r x y ∧ ¬ A x) p (par v) ∧ ¬ A (par v) := by
  classical
  set r' : V → V → Prop := fun x y => r x y ∧ ¬ A x with hr'
  have H1 : ∀ v, ReflTransGen r' p v → ∃ n, Path r' p n v := fun v h => path_of_rtg h
  have H2 : ∀ v, ∃ n, Path r p n v := fun v => path_of_rtg (hs p v)
  have back : ∀ {n v}, Path r' p n v → ReflTransGen r' p v := by
    intro n v h
    induction h with
    | zero => exact .refl
    | succ _ h2 ih => exact ih.tail h2
  -- parents inside D
  have P1 : ∀ v, v ≠ p → ∀ h : ReflTransGen r' p v,
      ∃ u, r' u v ∧ ∃ hu : ReflTransGen r' p u, Nat.find (H1 u hu) < Nat.find (H1 v h) := by
    intro v hv h
    have hm := Nat.find_spec (H1 v h)
    generalize hN : Nat.find (H1 v h) = N at hm
    cases hm with
    | zero => exact absurd rfl hv
    | succ h1 h2 => exact ⟨_, h2, back h1, Nat.lt_succ_of_le (Nat.find_min' _ h1)⟩
  have P2 : ∀ v, v ≠ p → ∃ u, r u v ∧ Nat.find (H2 u) < Nat.find (H2 v) := by
    intro v hv
    have hm := Nat.find_spec (H2 v)
    generalize hN : Nat.find (H2 v) = N at hm
    cases hm with
    | zero => exact absurd rfl hv
    | succ h1 h2 => exact ⟨_, h2, Nat.lt_succ_of_le (Nat.find_min' _ h1)⟩
  let par : V → V := fun v =>
    if hv : v = p then a else if h : ReflTransGen r' p v then (P1 v hv h).choose else (P2 v hv).choose
  have e0 : par p = a := by simp [par]
  have e1 : ∀ v (hv : v ≠ p) (h : ReflTransGen r' p v), par v = (P1 v hv h).choose := by
    intro v hv h; simp only [par, dif_neg hv, dif_pos h]
  have e2 : ∀ v (hv : v ≠ p) (h : ¬ ReflTransGen r' p v), par v = (P2 v hv).choose := by
    intro v hv h; simp only [par, dif_neg hv, dif_neg h]
  have R1 : ∀ N v (h : ReflTransGen r' p v), Nat.find (H1 v h) ≤ N → ∃ k, par^[k] v = p := by
    intro N
    induction N with
    | zero =>
      intro v h hN
      by_cases hv : v = p
      · exact ⟨0, hv⟩
      · obtain ⟨u, _, hu, hlt⟩ := P1 v hv h; omega
    | succ N ih =>
      intro v h hN
      by_cases hv : v = p
      · exact ⟨0, hv⟩
      · have hsp := (P1 v hv h).choose_spec
        rw [← e1 v hv h] at hsp
        obtain ⟨_, hu, hlt⟩ := hsp
        obtain ⟨k, hk⟩ := ih _ hu (by omega)
        exact ⟨k+1, by rw [iterate_succ_apply]; exact hk⟩
  have R2 : ∀ N v, Nat.find (H2 v) ≤ N → ∃ k, par^[k] v = p := by
    intro N
    induction N with
    | zero =>
      intro v hN
      by_cases hv : v = p
      · exact ⟨0, hv⟩
      · obtain ⟨u, _, hlt⟩ := P2 v hv; omega
    | succ N ih =>
      intro v hN
      by_cases hv : v = p
      · exact ⟨0, hv⟩
      by_cases h : ReflTransGen r' p v
      · exact R1 _ v h le_rfl
      · have hsp := (P2 v hv).choose_spec
        rw [← e2 v hv h] at hsp
        obtain ⟨_, hlt⟩ := hsp
        obtain ⟨k, hk⟩ := ih _ (by omega)
        exact ⟨k+1, by rw [iterate_succ_apply]; exact hk⟩
  refine ⟨par, ?_, e0, fun v => R2 _ v le_rfl, ?_⟩
  · intro v
    by_cases hv : v = p
    · subst hv; rw [e0]; exact hap
    by_cases h : ReflTransGen r' p v
    · rw [e1 v hv h]; exact (P1 v hv h).choose_spec.1.1
    · rw [e2 v hv h]; exact (P2 v hv).choose_spec.1
  · intro v hv h
    rw [e1 v hv h]
    exact ⟨(P1 v hv h).choose_spec.2.1, (P1 v hv h).choose_spec.1.2⟩

/-- A skeleton: one retained edge `par v → v` into every node, whose core (slow producers of the slow nodes)
is `core 1` (directed 3-cycle, E on `x`, `y`, not on `z`) or `core 2` (`x ⇄ y → z`, E on `x`, `z`, not on `y`). -/
def HasCore (r : V → V → Prop) (A : V → Prop) : Prop :=
  ∃ par : V → V, (∀ v, r (par v) v) ∧ ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    (∀ v, ∃ w, Hit par (fun t => t = x ∨ t = y ∨ t = z) v w) ∧
    ((A x ∧ A y ∧ ¬ A z ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par y) x
        ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par z) y
        ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par x) z) ∨
     (A x ∧ ¬ A y ∧ A z ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par y) x
        ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par x) y
        ∧ Hit par (fun t => t = x ∨ t = y ∨ t = z) (par z) y))

/-- If `u` recurs before meeting `t`, its orbit never meets `t`. -/
theorem no_recur (par : V → V) (u t : V) (m : ℕ) (hm : 0 < m) (h : par^[m] u = u)
    (hn : ∀ j < m, par^[j] u ≠ t) : ∀ k, par^[k] u ≠ t := by
  intro k
  have : par^[k] u = par^[k % m] u := by
    conv_lhs => rw [← Nat.mod_add_div k m, iterate_add_apply, iterate_mul]
    congr 1
    exact iterate_fixed h _
  rw [this]; exact hn _ (Nat.mod_lt _ hm)

/-- **Construction behind Theorem B.** -/
theorem core_of_excursion (r : V → V → Prop) (A : V → Prop) (hs : Strong r) (a b : V) (hab : a ≠ b)
    (ha : A a) (hb : A b) (h : Excursion r A a b) : HasCore r A := by
  classical
  obtain ⟨p, hap, hp, hpb⟩ := h
  obtain ⟨par, hr, hpa, horb, hD⟩ := exists_parent r A hs a p hap
  set r' : V → V → Prop := fun x y => r x y ∧ ¬ A x with hr'
  have hane : a ≠ p := fun h => hp (h ▸ ha)
  have hbne : b ≠ p := fun h => hp (h ▸ hb)
  -- in D, all iterates up to the first visit of p are in D, and not in A after the start
  have inD : ∀ v, ReflTransGen r' p v → ∀ m, (∀ j < m, par^[j] v ≠ p) →
      ReflTransGen r' p (par^[m] v) ∧ (0 < m → ¬ A (par^[m] v)) := by
    intro v hv m
    induction m with
    | zero => intro _; exact ⟨hv, fun h => absurd h (lt_irrefl _)⟩
    | succ m ih =>
      intro hj
      obtain ⟨i1, _⟩ := ih (fun j hj' => hj j (by omega))
      have := hD _ (hj m (by omega)) i1
      rw [iterate_succ_apply']
      exact ⟨this.1, fun _ => this.2⟩
  have hma := horb a
  set m := Nat.find hma with hmdef
  have hm : par^[m] a = p := Nat.find_spec hma
  have hmin : ∀ j < m, par^[j] a ≠ p := fun j hj => Nat.find_min hma hj
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; exact absurd hm hane
    · exact h0
  have norec : ∀ i j, i < j → j ≤ m → par^[i] a ≠ par^[j] a := by
    intro i j hij hjm he
    have h1 : par^[j - i] (par^[i] a) = par^[i] a := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, ← he]
    have := no_recur par (par^[i] a) p (j - i) (by omega) h1
      (fun k hk => by rw [← iterate_add_apply]; exact hmin _ (by omega)) (m - i)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
    exact this hm
  by_cases haD : ReflTransGen r' p a
  · -- core 2
    have hmb := horb b
    have hq : ∃ k, ∃ i ≤ m, par^[k] b = par^[i] a := by
      obtain ⟨k, hk⟩ := hmb; exact ⟨k, m, le_rfl, by rw [hk, hm]⟩
    set k := Nat.find hq with hkdef
    obtain ⟨i, him, hki⟩ := Nat.find_spec hq
    have hkmin : ∀ j < k, ∀ i ≤ m, par^[j] b ≠ par^[i] a := fun j hj i hi he =>
      Nat.find_min hq hj ⟨i, hi, he⟩
    have hbp : ∀ j < k, par^[j] b ≠ p := fun j hj => by rw [← hm]; exact hkmin j hj m le_rfl
    have nAa : ∀ j, 0 < j → j ≤ m → ¬ A (par^[j] a) := fun j h0 hj =>
      (inD a haD j (fun l hl => hmin l (by omega))).2 h0
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        have hki' : b = par^[i] a := by have := hki; rw [← hkdef, h0] at this; exact this
        rcases Nat.eq_zero_or_pos i with h1 | h1
        · rw [h1] at hki'; exact hab hki'.symm
        · exact nAa i h1 him (hki' ▸ hb)
      · exact h0
    have nAb : ∀ j, 0 < j → j ≤ k → ¬ A (par^[j] b) := fun j h0 hj =>
      (inD b hpb j (fun l hl => hbp l (by omega))).2 h0
    set q := par^[k] b with hqdef
    have hqA : ¬ A q := nAb k hk0 le_rfl
    have hqa : q ≠ a := fun h => hqA (h ▸ ha)
    have hqb : q ≠ b := fun h => hqA (h ▸ hb)
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h1 | h1
      · exact absurd (by rw [hki, h1]; rfl) hqa
      · exact h1
    have hqi : q = par^[i] a := hki
    refine ⟨par, hr, a, q, b, hqa.symm, hqb, hab, ?_, Or.inr ⟨ha, hqA, hb, ?_, ?_, ?_⟩⟩
    · intro v
      apply hit_exists
      obtain ⟨n, hn⟩ := horb v
      exact ⟨n+1, Or.inl (by rw [iterate_succ_apply', hn, hpa])⟩
    · -- par q → ... → p → a
      refine ⟨m - i, ?_, Or.inl rfl, ?_⟩
      · rw [← iterate_succ_apply, iterate_succ_apply', hqi, ← iterate_add_apply,
          Nat.sub_add_cancel him, hm, hpa]
      · intro j hj
        rw [← iterate_succ_apply, hqi, ← iterate_add_apply]
        have hn := nAa (j.succ + i) (by omega) (by omega)
        rintro (h | h | h)
        · exact hn (by rw [h]; exact ha)
        · exact norec i (j.succ + i) (by omega) (by omega) h.symm
        · exact hn (by rw [h]; exact hb)
    · refine ⟨i - 1, ?_, Or.inr (Or.inl rfl), ?_⟩
      · rw [← iterate_succ_apply, hqi]; congr 2; omega
      · intro j hj
        rw [← iterate_succ_apply]
        have hn := nAa j.succ (by omega) (by omega)
        rintro (h | h | h)
        · exact hn (by rw [h]; exact ha)
        · rw [hqi] at h; exact norec j.succ i (by omega) him h
        · exact hn (by rw [h]; exact hb)
    · refine ⟨k - 1, ?_, Or.inr (Or.inl rfl), ?_⟩
      · rw [← iterate_succ_apply, hqdef]; congr 2; omega
      · intro j hj
        rw [← iterate_succ_apply]
        have hn := nAb j.succ (by omega) (by omega)
        rintro (h | h | h)
        · exact hn (by rw [h]; exact ha)
        · exact hkmin j.succ (by omega) i him (h.trans hqi)
        · exact hn (by rw [h]; exact hb)
  · -- core 1
    have hex : ∃ i, 0 < i ∧ i ≤ m ∧ A (par^[i] a) := by
      by_contra hcon
      push Not at hcon
      apply haD
      have : ∀ j ≤ m, ReflTransGen r' p (par^[m - j] a) := by
        intro j
        induction j with
        | zero => intro _; rw [Nat.sub_zero, hm]
        | succ j ih =>
          intro hj
          refine (ih (by omega)).tail ?_
          have e : par^[m - j] a = par (par^[m - (j+1)] a) := by
            rw [← iterate_succ_apply' par]; congr 2; omega
          refine ⟨by rw [e]; exact hr _, hcon _ (by omega) (by omega)⟩
      simpa using this m le_rfl
    set i := Nat.find hex with hidef
    obtain ⟨hi0, him, hiA⟩ := Nat.find_spec hex
    have himin : ∀ j, 0 < j → j < i → ¬ A (par^[j] a) := fun j h0 hj hA =>
      Nat.find_min hex hj ⟨h0, by omega, hA⟩
    have himlt : i < m := by
      rcases Nat.lt_or_ge i m with h | h
      · exact h
      · have : i = m := le_antisymm him h
        exact absurd hiA (by rw [← hidef, this, hm]; exact hp)
    set e := par^[i] a with hedef
    have hea : e ≠ a := fun h => norec 0 i hi0 him h.symm
    have hep : e ≠ p := hmin i himlt
    refine ⟨par, hr, e, a, p, hea, hane, hep, ?_, Or.inl ⟨hiA, ha, hp, ?_, ?_, ?_⟩⟩
    · intro v
      apply hit_exists
      obtain ⟨n, hn⟩ := horb v
      exact ⟨n, Or.inr (Or.inr hn)⟩
    · refine ⟨i - 1, ?_, Or.inl rfl, ?_⟩
      · rw [← iterate_succ_apply, hedef]; congr 2; omega
      · intro j hj
        rw [← iterate_succ_apply]
        have hn := himin j.succ (by omega) (by omega)
        rintro (h | h | h)
        · exact hn (by rw [h]; exact hiA)
        · exact hn (by rw [h]; exact ha)
        · exact hmin j.succ (by omega) h
    · exact ⟨0, hpa, Or.inr (Or.inl rfl), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · refine ⟨m - i - 1, ?_, Or.inr (Or.inr rfl), ?_⟩
      · rw [← iterate_succ_apply, hedef, ← iterate_add_apply, ← hm]; congr 2; omega
      · intro j hj
        rw [← iterate_succ_apply, hedef, ← iterate_add_apply]
        rintro (h | h | h)
        · exact norec i (j.succ + i) (by omega) (by omega) h.symm
        · exact norec 0 (j.succ + i) (by omega) (by omega) h.symm
        · exact hmin (j.succ + i) (by omega) h

/-- **Claim in Theorem D.1**: with at least three nodes, some `c` has an in-neighbour `a` and an out-neighbour `b`,
all distinct. -/
theorem exists_two_step (r : V → V → Prop) (hs : Strong r) (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ a c b, a ≠ c ∧ c ≠ b ∧ a ≠ b ∧ r a c ∧ r c b := by
  by_contra hcon
  push Not at hcon
  -- an edge leaving and entering every node
  have out : ∀ x y, x ≠ y → ∃ z, z ≠ x ∧ r x z := by
    intro x y hxy
    by_contra h
    push Not at h
    have : ∀ t, ReflTransGen r x t → t = x := by
      intro t ht
      induction ht with
      | refl => rfl
      | tail _ h2 ih => subst ih; by_contra h3; exact h _ h3 h2
    exact hxy (this y (hs x y)).symm
  have stay : ∀ x y, x ≠ y → r x y → ∀ t, t = x ∨ t = y := by
    intro x y hxy h t
    have back : r y x := by
      obtain ⟨z, hz, hyz⟩ := out y x hxy.symm
      by_cases hzx : z = x
      · exact hzx ▸ hyz
      · exact absurd hyz (hcon x y z hxy hz.symm (Ne.symm hzx) h)
    induction hs x t with
    | refl => exact Or.inl rfl
    | @tail s t _ h2 ih =>
      by_cases h1 : t = x
      · exact Or.inl h1
      by_cases h3 : t = y
      · exact Or.inr h3
      rcases ih with rfl | rfl
      · exact absurd h2 (hcon y s t hxy.symm (Ne.symm h1) (Ne.symm h3) back)
      · exact absurd h2 (hcon x s t hxy (Ne.symm h3) (Ne.symm h1) h)
  obtain ⟨z, hz, huz⟩ := out u v huv
  have h1 := stay u z hz.symm huz v
  have h2 := stay u z hz.symm huz w
  rcases h1 with h1 | h1
  · exact huv h1.symm
  rcases h2 with h2 | h2
  · exact huw h2.symm
  exact hvw (h1.trans h2.symm)

/-- **Theorem D.1, combinatorial part**: with at least three reactions some assignment has a core. -/
theorem exists_assignment (r : V → V → Prop) (hs : Strong r) (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ A : V → Prop, HasCore r A := by
  obtain ⟨a, c, b, hac, hcb, hab, h1, h2⟩ := exists_two_step r hs u v w huv huw hvw
  refine ⟨fun t => t = a ∨ t = b, core_of_excursion r _ hs a b hab (Or.inl rfl) (Or.inr rfl) ⟨c, h1, ?_, ?_⟩⟩
  · rintro (h | h)
    · exact hac h.symm
    · exact hcb h
  · refine ReflTransGen.single ⟨h2, ?_⟩
    rintro (h | h)
    · exact hac h.symm
    · exact hcb h

/-- **Remark after Theorem D.2**: characteristic polynomial of the two-reaction Jacobian. -/
theorem two_charpoly (A B fe fx ge gy ka kb l : ℝ) :
    Matrix.det !![l + A, fe, -fx; ge, l + B, gy; ka, -kb, l] =
      l^3 + (A+B)*l^2 + (A*B - fe*ge + fx*ka + gy*kb)*l + (A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb) := by
  rw [Matrix.det_fin_three]; simp; ring

/-- Every root of that polynomial has negative real part. -/
theorem two_hurwitz (fe fx fl ua ka ge gy gm ub kb : ℝ) (h1 : 0 < fe) (h2 : 0 < fx) (h3 : 0 ≤ fl) (h4 : 0 < ua)
    (h5 : 0 < ka) (g1 : 0 < ge) (g2 : 0 < gy) (g3 : 0 ≤ gm) (g4 : 0 < ub) (g5 : 0 < kb) (A B : ℝ)
    (hA : A = fe+fx+fl+ua+ka) (hB : B = ge+gy+gm+ub+kb) :
    ∀ z : ℂ, z^3 + ((A+B : ℝ) : ℂ)*z^2 + ((A*B - fe*ge + fx*ka + gy*kb : ℝ) : ℂ)*z
      + ((A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb : ℝ) : ℂ) = 0 → z.re < 0 := by
  have a1 : 0 < A + B := by subst hA hB; positivity
  have a2 : 0 < A*B - fe*ge + fx*ka + gy*kb := by
    have : A*B - fe*ge + fx*ka + gy*kb = fe*(gy+gm+ub+kb) + (fx+fl+ua+ka)*B + fx*ka + gy*kb := by
      subst hA hB; ring
    rw [this]; subst hB; positivity
  have a3 : 0 < A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb := by subst hA hB; positivity
  have a4 : 0 < (A+B)*(A*B - fe*ge + fx*ka + gy*kb) - (A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb) := by
    have : (A+B)*(A*B - fe*ge + fx*ka + gy*kb) - (A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb)
        = A*fx*ka + B*gy*kb + (A*(fe*(gy+gm+ub+kb) + (fx+fl+ua+ka)*(ge+gy+gm+ub+kb)) - fe*gy*ka)
          + (B*(ge*(fx+fl+ua+ka) + (gy+gm+ub+kb)*(fe+fx+fl+ua+ka)) - fx*ge*kb) := by subst hA hB; ring
    rw [this]
    have t1 : 0 < A*(fe*(gy+gm+ub+kb) + (fx+fl+ua+ka)*(ge+gy+gm+ub+kb)) - fe*gy*ka := by
      subst hA; ring_nf; positivity
    have t2 : 0 < B*(ge*(fx+fl+ua+ka) + (gy+gm+ub+kb)*(fe+fx+fl+ua+ka)) - fx*ge*kb := by
      subst hB; ring_nf; positivity
    have : 0 < A := by subst hA; positivity
    have : 0 < B := by subst hB; positivity
    positivity
  generalize A*B - fe*ge + fx*ka + gy*kb = p2 at *
  generalize A*gy*kb + B*fx*ka + fe*gy*ka + fx*ge*kb = p3 at *
  generalize A + B = p1 at *
  intro z hz
  by_contra hre
  push Not at hre
  have e1 := congrArg Complex.re hz
  have e2 := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at e1 e2
  set x := z.re
  set y := z.im
  by_cases hy : y = 0
  · rw [hy] at e1
    have : 0 < x*x*x + p1*(x*x) + p2*x + p3 := by positivity
    nlinarith
  · have hy2 : y*y = 3*x*x + 2*p1*x + p2 := by
      have : y*(y*y - (3*x*x + 2*p1*x + p2)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hy
      · linarith
    have key : 8*x*x*x + 8*p1*x*x + (2*p2 + 2*p1*p1)*x + (p1*p2 - p3) = 0 := by
      have : x*x*x - 3*x*(y*y) + p1*(x*x - y*y) + p2*x + p3 = 0 := by linarith
      rw [hy2] at this; linarith
    have : 0 ≤ 8*x*x*x + 8*p1*x*x + (2*p2 + 2*p1*p1)*x := by positivity
    linarith

/-- Fast block of Lemma 2: both eigenvalues of `[[-e,1],[e,-2]]` have negative real part. -/
theorem fast_block (e : ℝ) (he : 0 < e) :
    Matrix.trace !![-e, 1; e, -2] < 0 ∧ 0 < Matrix.det !![-e, 1; e, -2] := by
  constructor
  · simp [Matrix.trace_fin_two]; linarith
  · simp [Matrix.det_fin_two]; linarith

end SharedEnzyme
#print axioms SharedEnzyme.core_of_excursion
#print axioms SharedEnzyme.exists_assignment
#print axioms SharedEnzyme.two_charpoly
#print axioms SharedEnzyme.two_hurwitz
#print axioms SharedEnzyme.fast_block
