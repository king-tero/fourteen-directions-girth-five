import Affine.SmallChecks

namespace GirFive

theorem small_bound (p r d j : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 2 ≤ r)
    (hq : p ^ r < 80 * p) (hd : d ≤ p - 1) (hj : 2 * j ≤ p - 1 - d)
    (hl : p / 2 - j ≤ d) :
    StrictWithin p (p ^ r) d (cap p d j) ∨ (p = 13 ∧ r = 2 ∧ d = 9 ∧ j = 0) := by
  have hm := small_pair_mem p r hp hp3 hr hq
  have hc := List.all_eq_true.mp small_checks (p, r) hm
  exact smallCheck_sound p r d j hc hp3 hd hj hl

end GirFive
