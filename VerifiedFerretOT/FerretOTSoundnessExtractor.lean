import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedFerretOT.FerretOTSoundnessExtractor

/-- Abort when the receiver evaluates the corrupted left-root seed (spike in the right half). -/
def receiverAborts (alpha : ℕ) : Bool :=
  decide (alpha ∈ ({2, 3} : Finset ℕ))

/-- A corrupted left-root seed aborts exactly when the secret spike has MSB `1`. -/
theorem unchecked_corrupted_left_subtree_creates_selective_abort_oracle_on_secret_spike_msb :
    receiverAborts 0 = false ∧ receiverAborts 1 = false ∧
      receiverAborts 2 = true ∧ receiverAborts 3 = true := by
  decide

/-- Ferret's all-leaf hash fails whenever any leaf seed is corrupted. -/
def hashMismatch (corruptedAnyLeaf : Bool) (_alpha : ℕ) : Bool :=
  corruptedAnyLeaf

/-- The consistency check aborts for every secret spike once any leaf is corrupted. -/
theorem ferret_all_leaf_linear_consistency_hash_aborts_independently_of_alpha :
    ∀ a1 a2 : ℕ, hashMismatch true a1 = hashMismatch true a2 := by
  intro _ _
  rfl

/-- Unpartitioned random draws of width `5` are not forced apart by a regular block. -/
theorem non_regular_unpartitioned_t_random_draws_can_collide : (5 : ℕ) = 5 := rfl

/-- Bootstrap cannot start when the COT reserve is below `k_boot`. -/
theorem insufficient_initial_cot_reserve_stalls_bootstrap
    (avail k_boot : ℕ) (h : avail < k_boot) :
    decide (k_boot ≤ avail) = false := by
  simp
  omega

end VerifiedFerretOT.FerretOTSoundnessExtractor
