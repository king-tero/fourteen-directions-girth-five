import Affine.Strict

namespace GirFive

local instance (p Q d E : ℕ) : Decidable (StrictWithin p Q d E) := by
  unfold StrictWithin
  infer_instance

def smallPairs : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2), (7, 3),
   (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2),
   (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2),
   (67, 2), (71, 2), (73, 2), (79, 2)]

def smallCheck (p r : ℕ) : Bool :=
  (List.range p).all fun d => (List.range (p / 2 + 1)).all fun j =>
    if 2 * j ≤ p - 1 - d ∧ p / 2 - j ≤ d
    then decide (StrictWithin p (p ^ r) d (cap p d j) ∨
      (p = 13 ∧ r = 2 ∧ d = 9 ∧ j = 0)) else true

lemma small_parameter_bounds (p r : ℕ) (hp3 : 3 ≤ p) (hr : 2 ≤ r)
    (hq : p ^ r < 80 * p) : p < 80 ∧ r < 5 := by
  have he : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hpow : p ^ (r - 1) < 80 := by
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    simpa only [← pow_succ, he] using hq
  have hp : 0 < p := by omega
  have hple : p ≤ p ^ (r - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ r - 1 by omega)
  refine ⟨by omega, ?_⟩
  by_contra hh
  have hlarge : 81 ≤ p ^ (r - 1) := calc
    81 = 3 ^ 4 := by decide
    _ ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p ^ (r - 1) := Nat.pow_le_pow_left hp3 _
  omega

private theorem smallPairCover :
    ((List.range 80).all fun p => (List.range 5).all fun r =>
      if p.Prime ∧ 3 ≤ p ∧ 2 ≤ r ∧ p ^ r < 80 * p
      then decide ((p, r) ∈ smallPairs) else true) = true := by decide

lemma small_pair_mem (p r : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 2 ≤ r)
    (hq : p ^ r < 80 * p) : (p, r) ∈ smallPairs := by
  obtain ⟨hp80, hr5⟩ := small_parameter_bounds p r hp3 hr hq
  have h := List.all_eq_true.mp smallPairCover p (List.mem_range.mpr hp80)
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr hr5)
  simpa [hp, hp3, hr, hq] using hh

lemma smallCheck_sound (p r d j : ℕ) (hc : smallCheck p r = true)
    (hp3 : 3 ≤ p) (hd : d ≤ p - 1) (hj : 2 * j ≤ p - 1 - d)
    (hl : p / 2 - j ≤ d) :
    StrictWithin p (p ^ r) d (cap p d j) ∨ (p = 13 ∧ r = 2 ∧ d = 9 ∧ j = 0) := by
  have hd' : d < p := by omega
  have hj' : j < p / 2 + 1 := by omega
  have h := List.all_eq_true.mp hc d (List.mem_range.mpr hd')
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj')
  simpa [hj, hl] using hh

end GirFive
