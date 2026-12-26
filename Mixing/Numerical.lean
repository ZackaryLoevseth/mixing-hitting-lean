module

public import Mixing.Certificates

@[expose] public section

noncomputable section
open Finset
namespace Mixing
set_option maxHeartbeats 1500000
theorem above_2 : 1 < level 2 := by
  apply level_above <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_2 : level 2 < 1.08 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem above_3 : 1.08 < level 3 := by
  apply level_above <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem above_4 : 1.0879981719 < level 4 := by
  apply level_above <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_4 : level 4 < 1.0879981720 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_3 : level 3 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_5 : level 5 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_6 : level 6 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_7 : level 7 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_8 : level 8 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_9 : level 9 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_10 : level 10 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

theorem below_11 : level 11 < 1.0879 := by
  apply level_below <;> norm_num [tenUpper,seriesPart,Finset.sum_range_succ,Nat.factorial]

end Mixing

