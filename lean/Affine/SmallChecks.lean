import Affine.SmallCore

namespace GirFive

set_option maxRecDepth 2048

private theorem small_3_2 : smallCheck 3 2 = true := by decide

private theorem small_3_3 : smallCheck 3 3 = true := by decide

private theorem small_3_4 : smallCheck 3 4 = true := by decide

private theorem small_5_2 : smallCheck 5 2 = true := by decide

private theorem small_5_3 : smallCheck 5 3 = true := by decide

private theorem small_7_2 : smallCheck 7 2 = true := by decide

private theorem small_7_3 : smallCheck 7 3 = true := by decide

private theorem small_11_2 : smallCheck 11 2 = true := by decide

private theorem small_13_2 : smallCheck 13 2 = true := by decide

private theorem small_17_2 : smallCheck 17 2 = true := by decide

private theorem small_19_2 : smallCheck 19 2 = true := by decide

private theorem small_23_2 : smallCheck 23 2 = true := by decide

private theorem small_29_2 : smallCheck 29 2 = true := by decide

private theorem small_31_2 : smallCheck 31 2 = true := by decide

private theorem small_37_2 : smallCheck 37 2 = true := by decide

private theorem small_41_2 : smallCheck 41 2 = true := by decide

private theorem small_43_2 : smallCheck 43 2 = true := by decide

private theorem small_47_2 : smallCheck 47 2 = true := by decide

private theorem small_53_2 : smallCheck 53 2 = true := by decide

private theorem small_59_2 : smallCheck 59 2 = true := by decide

private theorem small_61_2 : smallCheck 61 2 = true := by decide

private theorem small_67_2 : smallCheck 67 2 = true := by decide

private theorem small_71_2 : smallCheck 71 2 = true := by decide

private theorem small_73_2 : smallCheck 73 2 = true := by decide

private theorem small_79_2 : smallCheck 79 2 = true := by decide

theorem small_checks : (smallPairs.all fun pr => smallCheck pr.1 pr.2) = true := by
  simp only [smallPairs, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨small_3_2, small_3_3, small_3_4, small_5_2, small_5_3, small_7_2, small_7_3, small_11_2, small_13_2, small_17_2, small_19_2, small_23_2, small_29_2, small_31_2, small_37_2, small_41_2, small_43_2, small_47_2, small_53_2, small_59_2, small_61_2, small_67_2, small_71_2, small_73_2, small_79_2, True.intro⟩

end GirFive
