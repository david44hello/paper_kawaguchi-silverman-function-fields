-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Proofs.Trichotomy
public import KawaguchiSilverman.Proofs.Curves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The hyperbolic twist on a constant model

The untwisted orbit need not be dense. Commutation rules out a repeated point
by means of the fixed loci, and the Frobenius translates of the exceptional locus
exclude entry into that locus. Northcott finiteness then gives positivity.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-- A repeated untwisted point would put the twisted orbit in a fixed locus
from that time onward. -/
lemma p_twist_infinite {X : Type*} [TopologicalSpace X] [T1Space X]
    [IrreducibleSpace X] [Infinite X] (σ F : X → X) (P : X)
    (hc : Function.Commute σ F)
    (hfix : ∀ n : ℕ, 0 < n → IsClosed {Q | σ^[n] Q = Q} ∧ {Q | σ^[n] Q = Q} ≠ Set.univ)
    (hd : Dense (Set.range fun n : ℕ => (σ ∘ F)^[n] P)) :
    (Set.range fun n : ℕ => σ^[n] P).Infinite := by
  have noRepeat (i j : ℕ) (hij : i < j) (heq : σ^[i] P = σ^[j] P) : False := by
    let k := j - i
    obtain ⟨hclosed, hne⟩ := hfix k (Nat.sub_pos_of_lt hij)
    have hper : σ^[k] (σ^[i] P) = σ^[i] P := by
      rw [← Function.iterate_add_apply, show k + i = j from Nat.sub_add_cancel hij.le]
      exact heq.symm
    have hinv : Set.MapsTo (σ ∘ F) {Q | σ^[k] Q = Q} {Q | σ^[k] Q = Q} := by
      intro Q hQ
      change σ^[k] Q = Q at hQ
      change σ^[k] (σ (F Q)) = σ (F Q)
      rw [Function.Commute.iterate_self σ k (F Q), hc.iterate_left k Q, hQ]
    apply p_avoids (σ ∘ F) P _ hclosed hne hinv hd i
    change σ^[k] ((σ ∘ F)^[i] P) = (σ ∘ F)^[i] P
    rw [hc.comp_iterate, Function.comp_apply, hc.iterate_iterate i i P,
      hc.iterate_iterate k i (σ^[i] P), hper]
  apply Set.infinite_range_of_injective
  intro i j hij
  exact le_antisymm (le_of_not_gt (fun h => noRepeat j i h hij.symm))
    (le_of_not_gt (fun h => noRepeat i j h hij))

/-- The constant-model hyperbolic subcase of Theorem 4.1. The finite-field
automorphism and Frobenius commute. The positive iterates of the automorphism
have proper closed fixed loci. The Frobenius translates of the exceptional
locus have closed proper union. With exact geometric height scaling, the
dense twisted orbit then forces positivity and has arithmetic degree `q μ`. -/
theorem thm_4_1_hyperbolic_proof {X : Type*} [TopologicalSpace X] [T1Space X]
    [IrreducibleSpace X] [Infinite X] (σ F : X → X) (S E : Set X)
    (hH hP hM : X → ℝ) (P : X) (q μ a b m c : ℝ)
    (hq : 1 < q) (hμ : 1 < μ) (hcomm : ∀ Q, σ (F Q) = F (σ Q))
    (hfix : ∀ n : ℕ, 0 < n → IsClosed {Q | σ^[n] Q = Q} ∧ {Q | σ^[n] Q = Q} ≠ Set.univ)
    (hS : Set.MapsTo σ S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hσP : ∀ Q, hP (σ Q) = μ * hP Q) (hσM : ∀ Q, hM (σ Q) = μ⁻¹ * hM Q)
    (hfP : ∀ Q, hP (F Q) = q * hP Q) (hfM : ∀ Q, hM (F Q) = q * hM Q)
    (ha : 0 < a) (habl : ∀ Q ∉ E, hH Q ≤ a * (hP Q + hM Q) + b)
    (hm : 0 < m) (hdom : ∀ Q, hP Q ≤ m * hH Q + c)
    (hEσ : Set.MapsTo σ E E) (hclosed : IsClosed (⋃ n : ℕ, F^[n] '' E))
    (hne : (⋃ n : ℕ, F^[n] '' E) ≠ Set.univ)
    (hdense : Dense (Set.range fun n : ℕ => (σ ∘ F)^[n] P)) :
    0 < hP P ∧ HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) := by
  have hc : Function.Commute σ F := hcomm
  let U := ⋃ n : ℕ, F^[n] '' E
  have hU : Set.MapsTo (σ ∘ F) U U := by
    intro Q hQ
    obtain ⟨n, R, hR, rfl⟩ := Set.mem_iUnion.mp hQ
    refine Set.mem_iUnion.mpr ⟨n+1, σ R, hEσ hR, ?_⟩
    rw [Function.comp_apply, ← Function.iterate_succ_apply' F n R, hc.iterate_right (n+1) R]
  have hout := p_avoids (σ ∘ F) P U hclosed hne hU hdense
  have hσout (n : ℕ) : σ^[n] P ∉ E := by
    intro h
    apply hout n
    rw [hc.comp_iterate, Function.comp_apply, hc.iterate_iterate n n P]
    exact Set.mem_iUnion.mpr ⟨n, _, h, rfl⟩
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpos : 0 < hP P := by
    by_contra! hzero
    have hp (n : ℕ) : hP (σ^[n] P) ≤ 0 := by
      induction n with
      | zero => exact hzero
      | succ n ih =>
        rw [Function.iterate_succ_apply', hσP]
        exact mul_nonpos_of_nonneg_of_nonpos hμ0.le ih
    have hn (n : ℕ) : hM (σ^[n] P) ≤ |hM P| := by
      induction n with
      | zero => exact le_abs_self _
      | succ n ih =>
        rw [Function.iterate_succ_apply', hσM]
        exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ μ⁻¹)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hμ.le))
    apply p_twist_infinite σ F P hc hfix hdense
    apply (hnorth (a * |hM P| + b)).subset
    rintro _ ⟨n, rfl⟩
    refine ⟨hS.iterate n hPS, (habl _ (hσout n)).trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [hp n, hn n]) ha.le) _
  have hqμ := one_lt_mul_of_lt_of_le hq hμ.le
  refine ⟨hpos, thm_4_1_hyperbolic_pos_proof σ F hP hH q μ m c hqμ hσP hfP
    hm hdom P hpos ?_⟩
  apply p_upper _ (orbitHeight (σ ∘ F) hP P) (orbitHeight (σ ∘ F) hM P)
    a b 0 _ (q * μ⁻¹) ha (by positivity)
    (mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hμ.le).trans hμ.le) hq0.le) hqμ.le
  · intro n
    apply habl
    intro h
    exact hout n (Set.mem_iUnion.mpr ⟨0, _, h, rfl⟩)
  · intro n
    unfold orbitHeight
    rw [Function.iterate_succ_apply', Function.comp_apply, hσP, hfP, zero_mul, add_zero]
    exact le_of_eq (by ring)
  · intro n
    unfold orbitHeight
    rw [Function.iterate_succ_apply', Function.comp_apply, hσM, hfM, zero_mul, add_zero]
    exact le_of_eq (by ring)

end KawaguchiSilverman
