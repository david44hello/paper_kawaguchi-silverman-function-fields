-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Function.Iterate

/-!
# Arithmetic degrees on curves and for Frobenius-twisted automorphisms

This file proves three results about the growth of orbit heights.

* `lemma_2_1_iv_proof`: if a height `h ≥ 0` satisfies Northcott's finiteness on an invariant set
  `S` and the recursion `|h(f(Q)) - d h(Q)| ≤ C₀ √(h⁺(Q))` with `d ≥ 1`, then every point of `S`
  with infinite forward orbit has arithmetic degree `d`.
* `thm_4_1_parabolic_proof`: for `f = σ ∘ F` with `σ`, `F` commuting and `h(F(Q)) = q h(Q)`,
  `q > 1`, a point off the constant locus has arithmetic degree `q`, given the upper bound.
* `thm_4_1_hyperbolic_pos_proof`: if a height `h_D` scales by `μ` under `σ` and by `q` under `F`,
  is dominated by `m h_H + c`, and `h_D(P) > 0`, then the arithmetic degree is `q μ`, given the
  upper bound.

The common tool is that geometric bounds `a rⁿ ≤ h⁺(uₙ)` or `h⁺(uₙ) ≤ A rⁿ` (with `a, A > 0`)
give the corresponding one-sided bound on `(h⁺(uₙ))^{1/n}`, since `a^{1/n} → 1`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## Geometric bounds and arithmetic degrees -/

lemma h3_one_le_hplus (x : ℝ) : 1 ≤ hplus x := le_max_left _ _

lemma h3_le_hplus (x : ℝ) : x ≤ hplus x := le_max_right _ _

/-- `a^{1/n} → 1` for `a > 0`. -/
lemma h3_tendsto_rpow_inv {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := ((Real.continuousAt_const_rpow (a := a) (b := 0) ha.ne').tendsto).comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [Function.comp_def] using h

lemma h3_root_ge (u : ℕ → ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {n : ℕ} (hn : n ≠ 0)
    (h : a * r ^ n ≤ hplus (u n)) : a ^ ((n : ℝ)⁻¹) * r ≤ rootSeq u n := by
  unfold rootSeq
  calc a ^ ((n : ℝ)⁻¹) * r = a ^ ((n : ℝ)⁻¹) * (r ^ n) ^ ((n : ℝ)⁻¹) := by
        rw [Real.pow_rpow_inv_natCast hr.le hn]
    _ = (a * r ^ n) ^ ((n : ℝ)⁻¹) := (Real.mul_rpow ha.le (pow_nonneg hr.le n)).symm
    _ ≤ hplus (u n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)

lemma h3_root_le (u : ℕ → ℝ) {A r : ℝ} (hA : 0 < A) (hr : 0 < r) {n : ℕ} (hn : n ≠ 0)
    (h : hplus (u n) ≤ A * r ^ n) : rootSeq u n ≤ A ^ ((n : ℝ)⁻¹) * r := by
  unfold rootSeq
  calc hplus (u n) ^ ((n : ℝ)⁻¹) ≤ (A * r ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by linarith [h3_one_le_hplus (u n)]) h (by positivity)
    _ = A ^ ((n : ℝ)⁻¹) * (r ^ n) ^ ((n : ℝ)⁻¹) := Real.mul_rpow hA.le (pow_nonneg hr.le n)
    _ = A ^ ((n : ℝ)⁻¹) * r := by rw [Real.pow_rpow_inv_natCast hr.le hn]

lemma h3_one_le_rootSeq (u : ℕ → ℝ) (n : ℕ) : 1 ≤ rootSeq u n :=
  Real.one_le_rpow (h3_one_le_hplus (u n)) (by positivity)

/-- A geometric lower bound `a rⁿ ≤ h⁺(uₙ)` gives `liminf (h⁺(uₙ))^{1/n} ≥ r`. -/
lemma h3_lowerDegGE_of_geom (u : ℕ → ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hev : ∀ᶠ n in atTop, a * r ^ n ≤ hplus (u n)) : LowerDegGE u r := by
  intro ε hε
  have hlt : (r - ε) / r < 1 := by rw [div_lt_one hr]; linarith
  have h2 : ∀ᶠ n : ℕ in atTop, (r - ε) / r < a ^ ((n : ℝ)⁻¹) :=
    (h3_tendsto_rpow_inv ha).eventually (lt_mem_nhds hlt)
  filter_upwards [h2, hev, eventually_ge_atTop 1] with n h2n hn hn1
  have hroot := h3_root_ge u ha hr (by omega) hn
  have hmul : (r - ε) / r * r ≤ a ^ ((n : ℝ)⁻¹) * r :=
    mul_le_mul_of_nonneg_right h2n.le hr.le
  have heq : (r - ε) / r * r = r - ε := by field_simp
  linarith

/-- A geometric upper bound `h⁺(uₙ) ≤ A rⁿ` gives `limsup (h⁺(uₙ))^{1/n} ≤ r`. -/
lemma h3_upperDegLE_of_geom (u : ℕ → ℝ) {A r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hev : ∀ᶠ n in atTop, hplus (u n) ≤ A * r ^ n) : UpperDegLE u r := by
  intro ε hε
  have hlt : 1 < (r + ε) / r := by rw [one_lt_div hr]; linarith
  have h2 : ∀ᶠ n : ℕ in atTop, A ^ ((n : ℝ)⁻¹) < (r + ε) / r :=
    (h3_tendsto_rpow_inv hA).eventually (gt_mem_nhds hlt)
  filter_upwards [h2, hev, eventually_ge_atTop 1] with n h2n hn hn1
  have hroot := h3_root_le u hA hr (by omega) hn
  have hmul : A ^ ((n : ℝ)⁻¹) * r ≤ (r + ε) / r * r :=
    mul_le_mul_of_nonneg_right h2n.le hr.le
  have heq : (r + ε) / r * r = r + ε := by field_simp
  linarith

/-- The two one-sided degree bounds give the arithmetic degree. -/
lemma h3_hasArithDeg_of (u : ℕ → ℝ) (lam : ℝ) (hup : UpperDegLE u lam)
    (hlow : LowerDegGE u lam) : HasArithDeg u lam := by
  unfold HasArithDeg
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hlow ((lam - b) / 2) (by linarith)] with n hn
    linarith
  · filter_upwards [hup ((b - lam) / 2) (by linarith)] with n hn
    linarith

/-! ## Lemma 2.1(4): the recursion `|h(f(Q)) - d h(Q)| ≤ C₀ √(h⁺(Q))` -/

/-- `C₀ √v ≤ ε v + C₀²/(4ε)` for `v ≥ 0`, `ε > 0`. -/
lemma h3_mul_sqrt_le (C0 v ε : ℝ) (hv : 0 ≤ v) (hε : 0 < ε) :
    C0 * Real.sqrt v ≤ ε * v + C0 ^ 2 / (4 * ε) := by
  have hs := Real.sq_sqrt hv
  have key : 0 ≤ ε * (Real.sqrt v - C0 / (2 * ε)) ^ 2 := by positivity
  have hexp : ε * (Real.sqrt v - C0 / (2 * ε)) ^ 2
      = ε * Real.sqrt v ^ 2 - C0 * Real.sqrt v + C0 ^ 2 / (4 * ε) := by
    field_simp
    ring
  rw [hs] at hexp
  linarith

/-- One step of the upper recursion for `vₙ = h⁺(uₙ)`. -/
lemma h3_hplus_step_upper (d C0 x y : ℝ) (hd : 1 ≤ d) (hC0 : 0 ≤ C0)
    (hy : y ≤ d * x + C0 * Real.sqrt (hplus x)) :
    hplus y ≤ d * hplus x + C0 * Real.sqrt (hplus x) := by
  have h1 := h3_one_le_hplus x
  have h2 := h3_le_hplus x
  have hs : 0 ≤ C0 * Real.sqrt (hplus x) := mul_nonneg hC0 (Real.sqrt_nonneg _)
  unfold hplus at *
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- For every `r > d` the orbit heights satisfy `h⁺(uₙ) ≤ A rⁿ` with `A > 0`. -/
lemma h3_curve_upper_geom (u : ℕ → ℝ) (d C0 : ℝ) (hd : 1 ≤ d) (hC0 : 0 ≤ C0)
    (hstep : ∀ n, u (n + 1) ≤ d * u n + C0 * Real.sqrt (hplus (u n))) (r : ℝ) (hr : d < r) :
    ∃ A > 0, ∀ n, hplus (u n) ≤ A * r ^ n := by
  set ε := (r - d) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  set B := C0 ^ 2 / (4 * ε) with hB_def
  have hB : 0 ≤ B := by positivity
  set s := d + ε with hs_def
  have hrs : 0 < r - s := by rw [hs_def, hε_def]; linarith
  refine ⟨max (hplus (u 0)) (B / (r - s)), ?_, ?_⟩
  · exact lt_of_lt_of_le one_pos ((h3_one_le_hplus _).trans (le_max_left _ _))
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    set A := max (hplus (u 0)) (B / (r - s))
    have hAB : B ≤ (r - s) * A := by
      have := le_max_right (hplus (u 0)) (B / (r - s))
      rw [div_le_iff₀ hrs] at this
      linarith
    have hA0 : 0 ≤ A := le_trans zero_le_one ((h3_one_le_hplus _).trans (le_max_left _ _))
    have hr1 : 1 ≤ r := by linarith
    have hpow : 1 ≤ r ^ k := one_le_pow₀ hr1
    have hv0 : 0 ≤ hplus (u k) := le_trans zero_le_one (h3_one_le_hplus _)
    have h1 := h3_hplus_step_upper d C0 (u k) (u (k + 1)) hd hC0 (hstep k)
    have h2 := h3_mul_sqrt_le C0 (hplus (u k)) ε hv0 hε
    have h3 : s * hplus (u k) ≤ s * (A * r ^ k) :=
      mul_le_mul_of_nonneg_left ih (by rw [hs_def]; linarith)
    have h4 : B ≤ (r - s) * A * r ^ k := by
      have : (r - s) * A ≤ (r - s) * A * r ^ k := by
        have hnn : 0 ≤ (r - s) * A := mul_nonneg hrs.le hA0
        nlinarith
      linarith
    rw [pow_succ]
    have : hplus (u (k + 1)) ≤ s * hplus (u k) + B := by
      rw [hs_def, hB_def]; linarith
    nlinarith

/-- Once `x ≥ max 1 ((C₀/(d-r))²)`, the lower recursion gives growth by the factor `r`. -/
lemma h3_step_lower (d C0 r x : ℝ) (hrd : r < d) (hx : max 1 ((C0 / (d - r)) ^ 2) ≤ x) :
    r * x ≤ d * x - C0 * Real.sqrt (hplus x) := by
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hhp : hplus x = x := max_eq_right hx1
  rw [hhp]
  have hdr : 0 < d - r := by linarith
  have hsq : C0 / (d - r) ≤ Real.sqrt x := by
    have h1 : Real.sqrt ((C0 / (d - r)) ^ 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hx)
    rw [Real.sqrt_sq_eq_abs] at h1
    exact le_trans (le_abs_self _) h1
  have hC : C0 ≤ (d - r) * Real.sqrt x := by
    rw [div_le_iff₀ hdr] at hsq; linarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
  have hsn := Real.sqrt_nonneg x
  nlinarith

/-- For every `r ∈ [1, d)` some orbit height exceeds the growth threshold, and from then on
`h⁺(uₙ) ≥ a rⁿ`. -/
lemma h3_curve_lower_geom (u : ℕ → ℝ) (d C0 r : ℝ) (hr1 : 1 ≤ r) (hrd : r < d)
    (hstep : ∀ n, d * u n - C0 * Real.sqrt (hplus (u n)) ≤ u (n + 1))
    (hlarge : ∀ R : ℝ, ∃ n, R < u n) :
    ∃ a > 0, ∀ᶠ n in atTop, a * r ^ n ≤ hplus (u n) := by
  set R := max 1 ((C0 / (d - r)) ^ 2) with hR_def
  obtain ⟨n0, hn0⟩ := hlarge R
  have hR1 : 1 ≤ R := le_max_left _ _
  have hgrow : ∀ k, r ^ k * u n0 ≤ u (n0 + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 1 ≤ r ^ k := one_le_pow₀ hr1
      have hu0 : 0 ≤ u n0 := by linarith
      have hge : R ≤ u (n0 + k) := by nlinarith
      have h1 := h3_step_lower d C0 r (u (n0 + k)) hrd hge
      have h2 := hstep (n0 + k)
      rw [pow_succ, ← add_assoc]
      have hr0 : 0 ≤ r := by linarith
      nlinarith
  have hrpos : 0 < r := by linarith
  refine ⟨1 / r ^ n0, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := hgrow k
  have hpk : 0 ≤ r ^ k := by positivity
  have h2 : r ^ k ≤ r ^ k * u n0 := by
    have : 1 ≤ u n0 := by linarith
    nlinarith
  have heq : 1 / r ^ n0 * r ^ (n0 + k) = r ^ k := by
    rw [pow_add]; field_simp
  rw [heq]
  linarith [h3_le_hplus (u (n0 + k))]

/-- Lemma 2.1(4): under the recursion `|h(f(Q)) - d h(Q)| ≤ C₀ √(h⁺(Q))` with `d ≥ 1` and
Northcott's finiteness on the invariant set `S`, a point of `S` with infinite forward orbit has
arithmetic degree `d`. (The hypothesis `0 ≤ h` is not used by the argument.) -/
theorem lemma_2_1_iv_proof {X : Type*} (f : X → X) (S : Set X) (h : X → ℝ) (d C0 : ℝ)
    (hd : 1 ≤ d)
    (hS : Set.MapsTo f S S) (_hnonneg : ∀ Q, 0 ≤ h Q)
    (hrec : ∀ Q, |h (f Q) - d * h Q| ≤ C0 * Real.sqrt (hplus (h Q)))
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S)
    (hinf : (Set.range fun n : ℕ => f^[n] P).Infinite) :
    HasArithDeg (orbitHeight f h P) d := by
  set u := orbitHeight f h P with hu_def
  have hsucc : ∀ n, u (n + 1) = h (f (f^[n] P)) := by
    intro n; simp only [hu_def, orbitHeight, Function.iterate_succ_apply']
  have hC0 : 0 ≤ C0 := by
    by_contra hneg
    push Not at hneg
    have hpos : 0 < Real.sqrt (hplus (h P)) :=
      Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (h3_one_le_hplus _))
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith [abs_nonneg (h (f P) - d * h P), hrec P]
  have hup_step : ∀ n, u (n + 1) ≤ d * u n + C0 * Real.sqrt (hplus (u n)) := by
    intro n
    have := (abs_le.1 (hrec (f^[n] P))).2
    rw [hsucc]; simp only [hu_def, orbitHeight]; linarith
  have hlow_step : ∀ n, d * u n - C0 * Real.sqrt (hplus (u n)) ≤ u (n + 1) := by
    intro n
    have := (abs_le.1 (hrec (f^[n] P))).1
    rw [hsucc]; simp only [hu_def, orbitHeight]; linarith
  apply h3_hasArithDeg_of
  · intro ε hε
    obtain ⟨A, hA, hbound⟩ :=
      h3_curve_upper_geom u d C0 hd hC0 hup_step (d + ε / 2) (by linarith)
    have := h3_upperDegLE_of_geom u hA (by linarith) (Eventually.of_forall hbound)
      (ε / 2) (by linarith)
    filter_upwards [this] with n hn
    linarith
  · intro ε hε
    rcases hd.lt_or_eq with hd1 | hd1
    · -- `d > 1`: the orbit heights are unbounded, then grow geometrically.
      have hlarge : ∀ R : ℝ, ∃ n, R < u n := by
        intro R
        by_contra hcon
        push Not at hcon
        apply hinf
        refine (hnorth R).subset ?_
        rintro _ ⟨n, rfl⟩
        exact ⟨hS.iterate n hP, hcon n⟩
      set r := max 1 (d - ε / 2) with hr_def
      have hr1 : 1 ≤ r := le_max_left _ _
      have hrd : r < d := max_lt hd1 (by linarith)
      obtain ⟨a, ha, hev⟩ := h3_curve_lower_geom u d C0 r hr1 hrd hlow_step hlarge
      have := h3_lowerDegGE_of_geom u ha (by linarith) hev (ε / 2) (by linarith)
      filter_upwards [this] with n hn
      have : d - ε / 2 ≤ r := le_max_right _ _
      linarith
    · -- `d = 1`: `(h⁺)^{1/n} ≥ 1` always.
      subst hd1
      exact Eventually.of_forall fun n => by linarith [h3_one_le_rootSeq u n]

/-! ## Theorem 4.1: Frobenius-twisted automorphisms -/

/-- A positive height bounded below by a positive constant on a finite set. -/
lemma h3_pos_lower_bound {X : Type*} (h : X → ℝ) (T : Set X) (hfin : T.Finite)
    (hpos : ∀ Q ∈ T, 0 < h Q) : ∃ c > 0, ∀ Q ∈ T, c ≤ h Q := by
  rcases T.eq_empty_or_nonempty with hT | hne
  · exact ⟨1, one_pos, by simp [hT]⟩
  · obtain ⟨Q0, hQ0, hmin⟩ := Set.exists_min_image T h hfin hne
    exact ⟨h Q0, hpos Q0 hQ0, hmin⟩

/-- Theorem 4.1, parabolic case: the orbit heights are at least `c q^n` with `c > 0`, which
together with the given upper bound yields arithmetic degree `q`. -/
theorem thm_4_1_parabolic_proof {X : Type*} (σ F : X → X) (S C : Set X) (h : X → ℝ) (q : ℝ)
    (hq : 1 < q) (hcomm : ∀ Q, σ (F Q) = F (σ Q)) (hfrob : ∀ Q, h (F Q) = q * h Q)
    (hσ : Set.MapsTo σ (S \ C) (S \ C)) (hpos : ∀ Q ∈ S \ C, 0 < h Q)
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S \ C)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) h P) q) :
    HasArithDeg (orbitHeight (σ ∘ F) h P) q := by
  have hc : Function.Commute σ F := hcomm
  have horbit : ∀ n, (σ ∘ F)^[n] P = F^[n] (σ^[n] P) := by
    intro n
    rw [hc.comp_iterate, Function.comp_apply]
    exact (hc.iterate_iterate n n) P
  have hFn : ∀ n Q, h (F^[n] Q) = q ^ n * h Q := by
    intro n
    induction n with
    | zero => intro Q; simp
    | succ k ih =>
      intro Q
      rw [Function.iterate_succ_apply', hfrob, ih, pow_succ]
      ring
  -- a positive lower bound for `h` on `S \ C`
  obtain ⟨c, hc0, hcT⟩ := h3_pos_lower_bound h {Q ∈ S \ C | h Q ≤ 1}
    ((hnorth 1).subset fun Q hQ => ⟨hQ.1.1, hQ.2⟩) fun Q hQ => hpos Q hQ.1
  have hlow : ∀ Q ∈ S \ C, min 1 c ≤ h Q := by
    intro Q hQ
    by_cases hQ1 : h Q ≤ 1
    · exact le_trans (min_le_right _ _) (hcT Q ⟨hQ, hQ1⟩)
    · exact le_trans (min_le_left _ _) (by linarith)
  apply h3_hasArithDeg_of _ _ hup
  refine h3_lowerDegGE_of_geom _ (a := min 1 c) (lt_min one_pos hc0) (by linarith)
    (Eventually.of_forall fun n => ?_)
  have hmem := hσ.iterate n hP
  have h1 := hlow _ hmem
  have hqn : 0 ≤ q ^ n := by positivity
  calc min 1 c * q ^ n ≤ q ^ n * h (σ^[n] P) := by nlinarith
    _ = orbitHeight (σ ∘ F) h P n := by rw [orbitHeight, horbit, hFn]
    _ ≤ hplus (orbitHeight (σ ∘ F) h P n) := h3_le_hplus _

/-- Theorem 4.1, hyperbolic case with `h_D(P) > 0`: `h_D` grows exactly like `(q μ)^n`, and
`h_H ≥ (h_D - c)/m`, which together with the given upper bound yields arithmetic degree `q μ`. -/
theorem thm_4_1_hyperbolic_pos_proof {X : Type*} (σ F : X → X) (hD hH : X → ℝ)
    (q μ m c : ℝ)
    (hqμ : 1 < q * μ) (hσ : ∀ Q, hD (σ Q) = μ * hD Q) (hfrob : ∀ Q, hD (F Q) = q * hD Q)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c) (P : X) (hP : 0 < hD P)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) hH P) (q * μ)) :
    HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) := by
  have hDn : ∀ n, hD ((σ ∘ F)^[n] P) = (q * μ) ^ n * hD P := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply, hσ, hfrob, ih, pow_succ]
      ring
  apply h3_hasArithDeg_of _ _ hup
  have hbig : ∀ᶠ n in atTop, 2 * c / hD P ≤ (q * μ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hqμ).eventually_ge_atTop _
  refine h3_lowerDegGE_of_geom _ (a := hD P / (2 * m)) (by positivity) (by linarith) ?_
  filter_upwards [hbig] with n hn
  have h1 := hdom ((σ ∘ F)^[n] P)
  rw [hDn] at h1
  have h2 : 2 * c ≤ (q * μ) ^ n * hD P := by
    rw [div_le_iff₀ hP] at hn; linarith
  have h3 : hD P / (2 * m) * (q * μ) ^ n ≤ hH ((σ ∘ F)^[n] P) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc hD P / (2 * m) * (q * μ) ^ n ≤ hH ((σ ∘ F)^[n] P) := h3
    _ = orbitHeight (σ ∘ F) hH P n := rfl
    _ ≤ hplus (orbitHeight (σ ∘ F) hH P n) := h3_le_hplus _

end KawaguchiSilverman
