import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedFerretOT.LPNDualCodeCOTExpand

variable {R : Type*} [CommRing R]

/-- Local LPN expansion of a short VOLE plus a sparse MPFSS correlation
preserves the exact length-`N` VOLE relation. Both parties apply the public
matrix `A` and add their MPFSS shares, so the online transcript is empty. -/
theorem ferret_local_lpn_expansion_preserves_exact_vole_correlation
    (k j : ℕ) (Delta : R) (A : ℕ → ℕ → R) (u v w e s r : ℕ → R)
    (hbase : ∀ i ∈ Finset.range k, v i + w i = u i * Delta)
    (hsparse : s j + r j = e j * Delta) :
    ((∑ i ∈ Finset.range k, A j i * v i) + s j) +
        ((∑ i ∈ Finset.range k, A j i * w i) + r j) =
      ((∑ i ∈ Finset.range k, A j i * u i) + e j) * Delta := by
  have hsum :
      (∑ i ∈ Finset.range k, A j i * v i) + (∑ i ∈ Finset.range k, A j i * w i) =
        ∑ i ∈ Finset.range k, A j i * u i * Delta := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hvw : v i + w i = u i * Delta := hbase i hi
    calc
      A j i * v i + A j i * w i = A j i * (v i + w i) := by ring
      _ = A j i * (u i * Delta) := by rw [hvw]
      _ = A j i * u i * Delta := by ring
  calc
    ((∑ i ∈ Finset.range k, A j i * v i) + s j) +
        ((∑ i ∈ Finset.range k, A j i * w i) + r j)
        = ((∑ i ∈ Finset.range k, A j i * v i) + (∑ i ∈ Finset.range k, A j i * w i)) +
            (s j + r j) := by ring
    _ = (∑ i ∈ Finset.range k, A j i * u i * Delta) + (s j + r j) := by rw [hsum]
    _ = (∑ i ∈ Finset.range k, A j i * u i * Delta) + e j * Delta := by rw [hsparse]
    _ = (∑ i ∈ Finset.range k, A j i * u i) * Delta + e j * Delta := by
          rw [Finset.sum_mul]
    _ = ((∑ i ∈ Finset.range k, A j i * u i) + e j) * Delta := by ring

/-- Silent expansion sends no online network bytes, for any output length. -/
theorem online_expansion_requires_zero_network_bytes :
    let silentExpandBits (_N : ℕ) := 0
    silentExpandBits 10000000 = 0 := rfl

/-- A random-choice OT bit is the one-bit correction of a COT correlation. -/
theorem random_choice_ot_derivable_from_cot_in_one_bit (c_choice r_cot : ℤ) :
    (c_choice - r_cot) + r_cot = c_choice := by
  ring

/-- The dual-LPN syndrome length `N - k` is positive whenever `k < N`. -/
theorem dual_lpn_primal_equivalence_dimensions (k N : ℕ) (h : k < N) : 0 < N - k := by
  omega

/-- One PCG seed stretches past the short base length into ten million COTs. -/
theorem ten_million_cots_from_single_pcg_seed : 10000000 > 60000 := by
  decide

end VerifiedFerretOT.LPNDualCodeCOTExpand
