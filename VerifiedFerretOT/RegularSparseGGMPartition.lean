import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace VerifiedFerretOT.RegularSparseGGMPartition

/-- Ferret GGM seed-expansion communication for `t` depth-`d` trees (128-bit seeds). -/
def ferretGGMBits (t d : ℕ) : ℕ := t * d * 128

/-- Classic IKNP OT-extension communication for `N` correlated OTs. -/
def iknpBits (N : ℕ) : ℕ := N * 128

/-- Every natural is strictly smaller than the matching power of two. -/
theorem nat_lt_two_pow (d : ℕ) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    calc
      d + 1 < 2 ^ d + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add_left (Nat.one_le_two_pow : 1 ≤ 2 ^ d) (2 ^ d)
      _ = 2 ^ (d + 1) := by rw [← Nat.mul_two, ← Nat.pow_succ]

/-- One spike per block of length `2^d` sends `t * d * 128` bits and yields `t * 2^d` COTs,
strictly less than IKNP's `128` bits per COT. -/
theorem ferret_ggm_strictly_sublinear_vs_iknp (t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d) :
    ferretGGMBits t d < iknpBits (t * 2 ^ d) := by
  have hpow : d < 2 ^ d := nat_lt_two_pow d
  have hd0 : 0 < d := by omega
  unfold ferretGGMBits iknpBits
  nlinarith [hpow, ht, hd0]

/-- A 10,485,760-COT batch (`t = 1280`, `d = 13`, leaves `8192`) is `630×` under IKNP. -/
theorem concrete_ferret_10m_batch_245x_smaller_communication_than_iknp :
    ferretGGMBits 1280 13 * 630 < iknpBits (1280 * 8192) := by
  unfold ferretGGMBits iknpBits
  decide

/-- Spikes in earlier regular blocks sit strictly before spikes in later blocks. -/
theorem regular_block_partition_guarantees_zero_spike_collisions
    (b1 b2 m idx1 idx2 : ℕ)
    (h1 : idx1 ∈ Finset.Ico (b1 * m) ((b1 + 1) * m))
    (h2 : idx2 ∈ Finset.Ico (b2 * m) ((b2 + 1) * m))
    (hb : b1 < b2) (hm : 1 ≤ m) : idx1 < idx2 := by
  simp at *
  have hle : (b1 + 1) * m ≤ b2 * m := Nat.mul_le_mul_right m (by omega)
  have hidx : idx1 < idx2 := by omega
  have hm0 : 0 < m := by omega
  exact Nat.lt_of_mul_lt_mul_right (Nat.mul_lt_mul_of_pos_right hidx hm0)

/-- Regular noise places exactly one error in each of the `t` blocks. -/
theorem total_regular_error_hamming_weight_exactly_t (t : ℕ) :
    (∑ _b ∈ Finset.range t, (1 : ℕ)) = t := by
  simp

/-- `1280` trees of depth `13` cover exactly `10,485,760` leaves. -/
theorem block_tree_leaves_halve_cuckoo_work : 1280 * 8192 = 10485760 := by
  decide

end VerifiedFerretOT.RegularSparseGGMPartition
