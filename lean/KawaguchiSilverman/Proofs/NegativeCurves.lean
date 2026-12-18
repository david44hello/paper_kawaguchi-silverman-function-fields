-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finiteness of negative curves and scalar pullback

The finite exceptional set has a finite forward-invariant enlargement:
adjoin the initial orbit segments from its images, stopping at the next
exceptional point. Injectivity and descent force this enlargement to be
the whole set.
-/

@[expose] public section

namespace KawaguchiSilverman

open Function

lemma p_finite_descent {I : Type*} (f : I → I) (hf : Injective f)
    (w : I → ℕ) (S : Set I) (hS : S.Finite) (hw : ∀ i ∉ S, w (f i) < w i) :
    Finite I := by
  have segment (i : I) : ∃ U : Set I, U.Finite ∧ i ∈ U ∧ ∀ j ∈ U, j ∉ S → f j ∈ U := by
    induction i using (measure w).wf.induction with
    | h i ih =>
      by_cases hi : i ∈ S
      · exact ⟨{i}, Set.finite_singleton i, rfl, by
          rintro _ rfl h
          exact (h hi).elim⟩
      obtain ⟨U, hU, hu, hnext⟩ := ih (f i) (hw i hi)
      refine ⟨insert i U, hU.insert i, Set.mem_insert _ _, ?_⟩
      rintro j (rfl | hj) h
      · exact Set.mem_insert_of_mem _ hu
      · exact Set.mem_insert_of_mem _ (hnext j hj h)
  choose U hU hu hnext using segment
  let W := S ∪ ⋃ s ∈ S, U (f s)
  have hW : W.Finite := hS.union (hS.biUnion fun s _ => hU (f s))
  have forward : Set.MapsTo f W W := by
    intro i hi
    by_cases h : i ∈ S
    · exact Or.inr (Set.mem_biUnion h (hu (f i)))
    obtain ⟨s, hs, hi'⟩ := Set.mem_iUnion₂.mp (hi.resolve_left h)
    exact Or.inr (Set.mem_biUnion hs (hnext (f s) i hi' h))
  let g : W → W := fun i => ⟨f i.val, forward i.prop⟩
  have hg : Injective g := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  let := hW.to_subtype
  have hall (i : I) : i ∈ W := by
    induction i using (measure w).wf.induction with
    | h i ih =>
      by_cases h : i ∈ S
      · exact Or.inl h
      obtain ⟨j, hj⟩ := Finite.surjective_of_injective hg ⟨f i, ih (f i) (hw i h)⟩
      have he : j.val = i := hf (congrArg Subtype.val hj)
      exact he ▸ j.prop
  exact Finite.of_surjective (Subtype.val : W → I) (fun i => ⟨⟨i, hall i⟩, rfl⟩)

/-- Negative-curve rigidity in Proposition 6.3. The curve classes `v i` span,
have negative integral self-intersections, and meet each other nonnegatively.
Pullback `T` scales intersections by `D²` and pulls the image of each curve
back to a positive multiple of it, with multiplier `q < D` off the finite
ramification set `S`. Then the curves are finite and some common iterate
acts by the scalar `D^k` on the entire space. -/
theorem prop_6_3_rigidity_proof {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : I → I) (v : I → V) (B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (q D : ℝ) (hq : 0 < q) (hqD : q < D)
    (hscale : ∀ x y, B (T x) (T y) = D ^ 2 * B x y)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (w : I → ℕ) (hw : ∀ i, 0 < w i) (hself : ∀ i, B (v i) (v i) = -(w i : ℝ))
    (hpair : ∀ i j, i ≠ j → 0 ≤ B (v i) (v j))
    (hpull : ∀ i, ∃ a : ℝ, 0 < a ∧ T (v (f i)) = a • v i)
    (S : Set I) (hS : S.Finite) (hgood : ∀ i ∉ S, T (v (f i)) = q • v i) :
    Finite I ∧ ∃ k : ℕ, 0 < k ∧ f^[k] = id ∧ T ^ k = (D ^ k) • LinearMap.id := by
  have hD := hq.trans hqD
  have hneg (i : I) : B (v i) (v i) < 0 := by
    rw [hself]
    exact neg_neg_of_pos (by exact_mod_cast hw i)
  have hf : Injective f := by
    intro i j hij
    by_contra h
    obtain ⟨a, ha, hia⟩ := hpull i
    obtain ⟨b, hb, hjb⟩ := hpull j
    have he : a • v i = b • v j := by rw [← hia, ← hjb, hij]
    have ht := congrArg (fun u => B u (v i)) he
    change B (a • v i) (v i) = B (b • v j) (v i) at ht
    rw [B.smul_left, B.smul_left] at ht
    exact (mul_neg_of_pos_of_neg ha (hneg i)).not_ge
      (ht.symm ▸ mul_nonneg hb.le (hpair j i (Ne.symm h)))
  have hdec (i : I) (hi : i ∉ S) : w (f i) < w i := by
    have eq := hscale (v (f i)) (v (f i))
    rw [hgood i hi, B.smul_left, B.smul_right, hself, hself] at eq
    have hwi : 0 < (w i : ℝ) := by exact_mod_cast hw i
    have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hqD hq.le (by decide : (2:ℕ) ≠ 0)) hwi
    have hlt' : (w (f i) : ℝ) < w i := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg D)
      linarith only [hlt, eq]
    exact_mod_cast hlt'
  have hfin := p_finite_descent f hf w S hS hdec
  let := Fintype.ofFinite I
  let k := (Fintype.card I).factorial
  have hk : f^[k] = id := injective_iff_iterate_factorial_card_eq_id.mp hf
  refine ⟨hfin, k, Nat.factorial_pos _, hk, LinearMap.ext_on_range hspan ?_⟩
  intro i
  have iter (n : ℕ) : ∃ a : ℝ, 0 < a ∧ (T ^ n) (v (f^[n] i)) = a • v i := by
    induction n with
    | zero => exact ⟨1, zero_lt_one, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := ih
      obtain ⟨b, hb, hh⟩ := hpull (f^[n] i)
      refine ⟨b*a, mul_pos hb ha, ?_⟩
      rw [iterate_succ_apply', pow_succ, Module.End.mul_apply, hh, map_smul, he, mul_smul]
  have scale (n : ℕ) : B ((T ^ n) (v i)) ((T ^ n) (v i)) = (D ^ n) ^ 2 * B (v i) (v i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, Module.End.mul_apply, hscale, ih, pow_succ]
      ring
  obtain ⟨a, ha, he⟩ := iter k
  rw [hk, id_eq] at he
  have hs := scale k
  rw [he, B.smul_left, B.smul_right, ← mul_assoc, ← sq] at hs
  have hsq := mul_right_cancel₀ (hneg i).ne hs
  have heq : a = D ^ k := (sq_eq_sq₀ ha.le (pow_nonneg hD.le _)).mp hsq
  rw [he, heq]
  rfl

end KawaguchiSilverman
