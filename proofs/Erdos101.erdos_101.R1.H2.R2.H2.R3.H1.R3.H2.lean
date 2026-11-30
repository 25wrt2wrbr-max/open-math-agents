import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3
import Mathlib

open Polynomial

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R3
-- Credit: @cipherianable

/-!
# Univariate Restriction Bound for Bivariate Polynomials Along a Line
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R3.H2 := by
  classical
  intro d F hdeg p₀ v t₀ ht₀ R
  let lin : Fin 2 → Polynomial ℝ := fun i => C (p₀ i) + X * C (v i)
  let g : Polynomial ℝ := MvPolynomial.aeval lin F
  have heval_gen : ∀ (P : MvPolynomial (Fin 2) ℝ) (t : ℝ),
      (MvPolynomial.aeval lin P).eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp [lin, eval_C]
    | add p q ihp ihq =>
      simp [map_add, eval_add, ihp, ihq]
    | mul_X p i ihp =>
      rw [map_mul, eval_mul, ihp, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      simp only [lin, eval_add, eval_mul, eval_C, eval_X]
  have heval : ∀ t : ℝ, g.eval t = MvPolynomial.eval (fun i => p₀ i + t * v i) F :=
    fun t => heval_gen F t
  have hg0 : g ≠ 0 := by
    intro h0
    apply ht₀
    rw [← heval t₀, h0, eval_zero]
  have hlin_deg : ∀ i : Fin 2, (lin i).natDegree ≤ 1 := by
    intro i
    dsimp [lin]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  have hg_deg : g.natDegree ≤ F.totalDegree := by
    have hsum : g = ∑ s ∈ F.support,
        C (F.coeff s) * ∏ i ∈ s.support, (lin i) ^ (s i) := by
      conv_lhs => rw [show g = MvPolynomial.aeval lin F from rfl, F.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.aeval_monomial, algebraMap_eq]
      rfl
    rw [hsum]
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    have hterm : ∑ i ∈ s.support, ((lin i) ^ (s i)).natDegree ≤ ∑ i ∈ s.support, s i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (s i) (hlin_deg i))
    exact hterm.trans (MvPolynomial.le_totalDegree hs)
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      g.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, heval t]
    exact ht.2
  calc
    (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card
      ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    _ ≤ g.natDegree := card_roots' g
    _ ≤ F.totalDegree := hg_deg
    _ ≤ d := hdeg
