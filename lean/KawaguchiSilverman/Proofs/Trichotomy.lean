-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Growth of heights in the elliptic and contracting hyperbolic cases

For each rate strictly between one and the leading eigenvalue, the expanding height
eventually dominates both the contracting height and a large constant. Once this happens,
the square-root errors are small enough for the expanding height to keep its lead.
The elliptic case uses a zero second height.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-- A dense orbit cannot enter a proper closed forward-invariant subset.
Otherwise the complement meets the orbit in at most a finite initial segment. -/
lemma p_avoids {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (P : X) (E : Set X) (hE : IsClosed E) (hne : E ≠ Set.univ)
    (hinv : Set.MapsTo f E E) (hd : Dense (Set.range fun n : ℕ => f^[n] P)) (n : ℕ) :
    f^[n] P ∉ E := by
  intro hn
  let F := (fun i : ℕ => f^[i] P) '' Set.Iio n
  have hF : F.Finite := (Set.finite_Iio n).image _
  have hnc : F ≠ Set.univ := fun h => Set.infinite_univ (h ▸ hF)
  have hopen := hE.isOpen_compl.inter hF.isClosed.isOpen_compl
  have hex := nonempty_preirreducible_inter hE.isOpen_compl hF.isClosed.isOpen_compl
    (Set.nonempty_compl.mpr hne) (Set.nonempty_compl.mpr hnc)
  obtain ⟨_, ⟨hx, hy⟩, i, rfl⟩ := dense_iff_inter_open.mp hd _ hopen hex
  rcases lt_or_ge i n with hi | hi
  · exact hy ⟨i, hi, rfl⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    change f^[n + j] P ∉ E at hx
    rw [add_comm, Function.iterate_add_apply] at hx
    exact hx (hinv.iterate j hn)

/-- Northcott finiteness on the field of definition makes the ample height unbounded. -/
lemma p_unbounded {X : Type*} [TopologicalSpace X] [T1Space X] [Infinite X]
    (f : X → X) (P : X) (S : Set X) (h : X → ℝ) (hS : Set.MapsTo f S S) (hp : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite)
    (hd : Dense (Set.range fun n : ℕ => f^[n] P)) (M : ℝ) :
    ∃ n : ℕ, M < h (f^[n] P) := by
  by_contra! hb
  have hfin : (Set.range fun n : ℕ => f^[n] P).Finite := by
    apply (hnorth M).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨hS.iterate n hp, hb n⟩
  have heq := hd.closure_eq
  rw [hfin.isClosed.closure_eq] at heq
  exact Set.infinite_univ (α := X) (heq ▸ hfin)

/-- Compare the ample height with a common upper bound for the two heights. -/
lemma p_clamp {z x y a b u : ℝ} (ha : 0 < a) (hz : z ≤ a * (x + y) + b)
    (hu : 1 ≤ u) (hx : x ≤ u) (hy : y ≤ u) :
    hplus z ≤ (2 * a + |b| + 1) * u := by
  have hub := mul_le_mul_of_nonneg_left hu (abs_nonneg b)
  have hux := mul_le_mul_of_nonneg_left (add_le_add hx hy) ha.le
  have hau := mul_nonneg ha.le (zero_le_one.trans hu)
  unfold hplus
  apply max_le <;> linarith [abs_nonneg b, le_abs_self b]

/-- Above a uniform threshold, the error is small relative to the common bound. -/
lemma p_threshold (a b C δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ u ≥ R, ∀ z x y : ℝ, z ≤ a * (x + y) + b → x ≤ u → y ≤ u →
      C * Real.sqrt (hplus z) ≤ δ * u := by
  let K := 2 * a + |b| + 1
  refine ⟨max 1 (C ^ 2 * K / δ ^ 2), le_max_left _ _, ?_⟩
  intro u hu z x y hz hx hy
  have hu1 := (le_max_left _ _).trans hu
  have hu0 := zero_le_one.trans hu1
  have hK : C ^ 2 * K ≤ u * δ ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < δ ^ 2)).mp ((le_max_right _ _).trans hu)
  apply le_of_sq_le_sq _ (mul_nonneg hδ.le hu0)
  calc
    _ = C ^ 2 * hplus z := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ hplus z from zero_le_one.trans (le_max_left 1 z))]
    _ ≤ C ^ 2 * (K * u) :=
      mul_le_mul_of_nonneg_left (p_clamp ha hz hu1 hx hy) (sq_nonneg _)
    _ = C ^ 2 * K * u := (mul_assoc _ _ _).symm
    _ ≤ u * δ ^ 2 * u := mul_le_mul_of_nonneg_right hK hu0
    _ = _ := by ring

/-- A fixed positive multiple does not change exponential growth. -/
lemma p_root_lower {u : ℕ → ℝ} {a r t : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (ht : t < r)
    (h : ∀ᶠ n in atTop, a * r ^ n ≤ hplus (u n)) :
    ∀ᶠ n in atTop, t ≤ rootSeq u n := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => a ^ (n : ℝ)⁻¹ * r) atTop (𝓝 r) := by
    simpa using (((tendsto_const_nhds (x := a)).rpow hi (Or.inl ha.ne')).mul_const r)
  filter_upwards [h, hl.eventually (lt_mem_nhds ht), eventually_gt_atTop 0] with n hn hlt hpos
  have hle := Real.rpow_le_rpow (by positivity : 0 ≤ a * r ^ n) hn
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [Real.mul_rpow ha.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hpos.ne'] at hle
  exact hlt.le.trans hle

/-- An unbounded orbit eventually enters the region where the expanding height
dominates. Until entry, both heights stay below the starting barrier. -/
lemma p_entry (H x y : ℕ → ℝ) (a b C μ R : ℝ) (ha : 0 < a)
    (hμ : 0 ≤ μ) (hy0 : y 0 ≤ R)
    (hcmp : ∀ n, H n ≤ a * (x n + y n) + b)
    (hy : ∀ n, y (n+1) ≤ μ * y n + C * Real.sqrt (hplus (H n)))
    (herr : ∀ n, x n ≤ R → y n ≤ R → C * Real.sqrt (hplus (H n)) ≤ (1 - μ) * R)
    (hunb : ∀ B, ∃ n, B < H n) :
    ∃ n, R ≤ x n ∧ y n ≤ x n := by
  by_contra! hnone
  have hx (n) (hyn : y n ≤ R) : x n ≤ R := by
    by_contra! h
    exact (hnone n h.le).not_ge (hyn.trans h.le)
  have hbound (n) : y n ≤ R := by
    induction n with
    | zero => exact hy0
    | succ n ih =>
      calc
        _ ≤ μ * R + (1 - μ) * R := (hy n).trans
          (add_le_add (mul_le_mul_of_nonneg_left ih hμ) (herr n (hx n ih) ih))
        _ = R := by ring
  obtain ⟨n, hn⟩ := hunb (a * (R + R) + b)
  exact hn.not_ge ((hcmp n).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add (hx n (hbound n)) (hbound n)) ha.le) _))

/-- For any rate below the leading one, the orbit eventually grows at least
geometrically at that rate. -/
lemma p_escape (H x y : ℕ → ℝ) (a b C L μ r : ℝ)
    (ha : 0 < a) (hμ : 0 ≤ μ) (hμ1 : μ < 1) (hr : 1 < r) (hrL : r < L)
    (hcmp : ∀ n, H n ≤ a * (x n + y n) + b)
    (hx : ∀ n, L * x n - C * Real.sqrt (hplus (H n)) ≤ x (n+1))
    (hy : ∀ n, y (n+1) ≤ μ * y n + C * Real.sqrt (hplus (H n)))
    (hunb : ∀ B, ∃ n, B < H n) :
    ∃ N, ∀ k : ℕ, r ^ k ≤ x (N+k) := by
  let δ := min (L - r) (1 - μ)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hrL) (sub_pos.mpr hμ1)
  obtain ⟨R, hR, herr⟩ := p_threshold a b C δ ha hδ
  let B := max R (y 0)
  have hRB : R ≤ B := le_max_left _ _
  have hB : 1 ≤ B := hR.trans hRB
  have hsmall (n : ℕ) (u : ℝ) (hu : B ≤ u) (hxu : x n ≤ u) (hyu : y n ≤ u) :
      C * Real.sqrt (hplus (H n)) ≤ δ * u :=
    herr u (hRB.trans hu) _ _ _ (hcmp n) hxu hyu
  have hyB (n) (hxn : x n ≤ B) (hyn : y n ≤ B) :
      C * Real.sqrt (hplus (H n)) ≤ (1 - μ) * B :=
    (hsmall n B le_rfl hxn hyn).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans hB))
  obtain ⟨N, hN, hxy⟩ := p_entry H x y a b C μ B ha hμ (le_max_right _ _) hcmp hy hyB hunb
  have grow (k : ℕ) : B ≤ x (N+k) ∧ y (N+k) ≤ x (N+k) ∧ r ^ k ≤ x (N+k) := by
    induction k with
    | zero => exact ⟨hN, hxy, by simpa using hB.trans hN⟩
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ']
      obtain ⟨hu, hv, hw⟩ := ih
      have hu0 := zero_le_one.trans (hB.trans hu)
      have he := hsmall (N+k) _ hu le_rfl hv
      have hstep : r * x (N+k) ≤ x (N+k+1) := by
        have he' := he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu0)
        linarith only [hx (N+k), he']
      have hmono : x (N+k) ≤ x (N+k+1) := (le_mul_of_one_le_left hu0 hr.le).trans hstep
      refine ⟨hu.trans hmono, ?_, (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hr.le)).trans hstep⟩
      have he' := he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu0)
      linarith only [hy (N+k), he', mul_le_mul_of_nonneg_left hv hμ, hmono]
  exact ⟨N, fun k => (grow k).2.2⟩

/-- The lower bound for the arithmetic degree, transferring from the leading height. -/
lemma p_lower (H x y : ℕ → ℝ) (a b C L μ m c : ℝ)
    (ha : 0 < a) (hμ : 0 ≤ μ) (hμ1 : μ < 1) (hL : 1 < L) (hm : 0 < m)
    (hcmp : ∀ n, H n ≤ a * (x n + y n) + b)
    (hdom : ∀ n, x n ≤ m * H n + c)
    (hx : ∀ n, L * x n - C * Real.sqrt (hplus (H n)) ≤ x (n+1))
    (hy : ∀ n, y (n+1) ≤ μ * y n + C * Real.sqrt (hplus (H n)))
    (hunb : ∀ B, ∃ n, B < H n) :
    LowerDegGE H L := by
  intro ε hε
  obtain ⟨r, hrt, hrL⟩ := exists_between (max_lt hL (sub_lt_self L hε))
  obtain ⟨hr, ht⟩ := max_lt_iff.mp hrt
  obtain ⟨N, hN⟩ := p_escape H x y a b C L μ r ha hμ hμ1 hr hrL hcmp hx hy hunb
  have hr0 : 0 < r := zero_lt_one.trans hr
  apply p_root_lower (a := (r ^ N * (m + |c|))⁻¹) (by positivity) hr0.le ht
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [inv_mul_le_iff₀ (by positivity : 0 < r ^ N * (m + |c|)), pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0.le _)
  refine (hN k).trans ((hdom _).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le)
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (le_max_left _ _)))

/-- A common geometric upper barrier controls both heights, including any
initial negative values. This also gives the upper degree bound directly. -/
lemma p_upper (H x y : ℕ → ℝ) (a b C L μ : ℝ)
    (ha : 0 < a) (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 1 ≤ L)
    (hcmp : ∀ n, H n ≤ a * (x n + y n) + b)
    (hx : ∀ n, x (n+1) ≤ L * x n + C * Real.sqrt (hplus (H n)))
    (hy : ∀ n, y (n+1) ≤ μ * y n + C * Real.sqrt (hplus (H n))) :
    UpperDegLE H L := by
  intro ε hε
  obtain ⟨r, hr, hre⟩ := exists_between (lt_add_of_pos_right L hε)
  obtain ⟨R, hR, herr⟩ := p_threshold a b C (r - L) ha (sub_pos.mpr hr)
  let B := max R (max (x 0) (y 0))
  have hRB : R ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_one.trans_le (hR.trans hRB)
  have hr1 : 1 ≤ r := hL.trans hr.le
  have hBr (n : ℕ) : R ≤ B * r ^ n :=
    hRB.trans (le_mul_of_one_le_right hB.le (one_le_pow₀ hr1))
  have hboth (n : ℕ) : x n ≤ B * r ^ n ∧ y n ≤ B * r ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    | succ n ih =>
      have he := herr _ (hBr n) _ _ _ (hcmp n) ih.1 ih.2
      have hstep : L * (B * r ^ n) + (r - L) * (B * r ^ n) = B * r ^ (n+1) := by
        rw [pow_succ]; ring
      have hmu := (mul_le_mul_of_nonneg_left ih.2 hμ).trans
        (mul_le_mul_of_nonneg_right hμL (zero_le_one.trans (hR.trans (hBr n))))
      exact ⟨(hx n).trans ((add_le_add (mul_le_mul_of_nonneg_left ih.1
        (zero_le_one.trans hL)) he).trans hstep.le),
        (hy n).trans ((add_le_add hmu he).trans hstep.le)⟩
  let D := (2 * a + |b| + 1) * B
  have hD : 0 < D := by unfold D; positivity
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => D ^ (n : ℝ)⁻¹ * r) atTop (𝓝 r) := by
    simpa using (((tendsto_const_nhds (x := D)).rpow hi (Or.inl hD.ne')).mul_const r)
  filter_upwards [hl.eventually (gt_mem_nhds hre), eventually_gt_atTop 0] with n hn hn0
  have hr0 := zero_le_one.trans hr1
  have hh : hplus (H n) ≤ D * r ^ n := by
    unfold D
    rw [mul_assoc]
    exact p_clamp ha (hcmp n) (hR.trans (hBr n)) (hboth n).1 (hboth n).2
  have hle := Real.rpow_le_rpow (show 0 ≤ hplus (H n) from zero_le_one.trans
    (le_max_left 1 _)) hh (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [Real.mul_rpow hD.le (pow_nonneg hr0 _), Real.pow_rpow_inv_natCast hr0 hn0.ne'] at hle
  exact hle.trans hn.le

theorem thm_2_5_hyperbolic_proof {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (S E : Set X) (hH hP hM : X → ℝ) (P : X)
    (lam1 lam2 C0 c1 c2 m c : ℝ) (hlam1 : 1 < lam1) (hlam2 : 0 < lam2) (hlam2' : lam2 < 1)
    (hS : Set.MapsTo f S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hrecP : ∀ Q, |hP (f Q) - lam1 * hP Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hrecM : ∀ Q, |hM (f Q) - lam2 * hM Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hc1 : 0 < c1) (habl : ∀ Q ∉ E, hH Q ≤ c1 * (hP Q + hM Q) + c2)
    (hm : 0 < m) (hdom : ∀ Q, hP Q ≤ m * hH Q + c)
    (hEclosed : IsClosed E) (hEne : E ≠ Set.univ) (hEinv : Set.MapsTo f E E)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    HasArithDeg (orbitHeight f hH P) lam1 := by
  let H := orbitHeight f hH P
  let x := orbitHeight f hP P
  let y := orbitHeight f hM P
  have hcmp (n : ℕ) : H n ≤ c1 * (x n + y n) + c2 :=
    habl _ (p_avoids f P E hEclosed hEne hEinv hdense n)
  have hxp (n : ℕ) : |x (n+1) - lam1 * x n| ≤ C0 * Real.sqrt (hplus (H n)) := by
    unfold x orbitHeight
    rw [Function.iterate_succ_apply']
    exact hrecP _
  have hy (n : ℕ) : y (n+1) ≤ lam2 * y n + C0 * Real.sqrt (hplus (H n)) := by
    have h : |y (n+1) - lam2 * y n| ≤ C0 * Real.sqrt (hplus (H n)) := by
      unfold y orbitHeight
      rw [Function.iterate_succ_apply']
      exact hrecM _
    linarith only [(abs_le.mp h).2]
  have hlo := p_lower H x y c1 c2 C0 lam1 lam2 m c hc1 hlam2.le hlam2' hlam1 hm
    hcmp (fun n => hdom _) (fun n => by linarith only [(abs_le.mp (hxp n)).1]) hy
    (p_unbounded f P S hH hS hPS hnorth hdense)
  have hup := p_upper H x y c1 c2 C0 lam1 lam2 hc1 hlam2.le (hlam2'.trans hlam1).le
    hlam1.le hcmp (fun n => by linarith only [(abs_le.mp (hxp n)).2]) hy
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨r, htr, hr⟩ := exists_between ht
    filter_upwards [hlo (lam1-r) (sub_pos.mpr hr)] with n hn
    exact htr.trans_le (by simpa using hn)
  · intro t ht
    obtain ⟨r, hr, hrt⟩ := exists_between ht
    filter_upwards [hup (r-lam1) (sub_pos.mpr hr)] with n hn
    exact lt_of_le_of_lt (by simpa using hn) hrt

theorem thm_2_5_elliptic_proof {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (S E : Set X) (hH hD : X → ℝ) (P : X) (lam1 C0 c1 c2 m c : ℝ)
    (hlam : 1 < lam1) (hS : Set.MapsTo f S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hrec : ∀ Q, |hD (f Q) - lam1 * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hc1 : 0 < c1) (habl : ∀ Q ∉ E, hH Q ≤ c1 * hD Q + c2)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c)
    (hEclosed : IsClosed E) (hEne : E ≠ Set.univ) (hEinv : Set.MapsTo f E E)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    HasArithDeg (orbitHeight f hH P) lam1 := by
  refine thm_2_5_hyperbolic_proof f S E hH hD (fun _ => 0) P lam1 (1/2) C0 c1 c2 m c
    hlam (by norm_num) (by norm_num) hS hPS hnorth hrec ?_ hc1 ?_ hm hdom
    hEclosed hEne hEinv hdense
  · intro Q
    simpa only [mul_zero, sub_zero, abs_zero] using (abs_nonneg _).trans (hrec Q)
  · simpa only [add_zero] using habl

end KawaguchiSilverman
