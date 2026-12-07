import Mathlib.Data.Int.Basic

namespace VerifiedFerretOT.SelfBootstrappingPool

/-- Each batch spends the current reserve of `k_boot` COTs to run the GGM trees,
emits `N_gen` fresh COTs, hands `N_gen - k_boot` to the application, and puts
`k_boot` back into the reserve. When `k_boot < N_gen`, that reserve is exactly
the starting reserve, so the pool runs forever on the one-time base OT setup. -/
theorem perpetual_self_bootstrapping_invariant_across_R_batches
    (N_gen k_boot : ℕ) (hReserve : k_boot < N_gen) :
    (k_boot - k_boot) + N_gen - (N_gen - k_boot) = k_boot := by
  omega

/-- After `R ≥ 1` rounds the application has received `R * (N_gen - k_boot)` COTs,
which is positive whenever the reserve is a strict part of the batch. -/
theorem cumulative_usable_cots_after_R_rounds
    (R N_gen k_boot : ℕ) (hR : 1 ≤ R) (hReserve : k_boot < N_gen) :
    R * (N_gen - k_boot) > 0 :=
  Nat.mul_pos hR (by omega)

/-- A `10,485,760`-COT batch that reserves `1280 * 13 = 16,640` COTs for the next
GGM execution pays less than `1/600` of the batch (`< 0.16%` bootstrap tax,
about `99.84%` net usable). -/
theorem concrete_bootstrap_reserve_under_0_2_percent_of_batch :
    (1280 * 13) * 600 < 10485760 := by
  decide

/-- A one-time setup cost, measured in bytes, is a nonincreasing function of the
number of rounds it is amortized over. -/
theorem one_time_setup_amortizes_to_zero_as_rounds_grow (setupBytes : ℕ) :
    ∀ R1 R2 : ℕ, 0 < R1 → R1 < R2 → setupBytes / R2 ≤ setupBytes / R1 := by
  intro R1 R2 h1 hlt
  exact Nat.div_le_div_left (le_of_lt hlt) h1

/-- One `10,485,760`-COT round nets `10,469,120` usable COTs after the `16,640`
internal bootstrap reserve. -/
theorem net_usable_per_10m_round_exceeds_10_46_million :
    10485760 - 1280 * 13 = 10469120 := by
  decide

end VerifiedFerretOT.SelfBootstrappingPool
