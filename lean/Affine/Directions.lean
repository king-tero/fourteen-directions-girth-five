import Affine.Labels

namespace GirFive

instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev BaseField := GaloisField 13 2

noncomputable def baseCoordinates : BaseField ≃ₗ[ZMod 13] (Fin 2 → ZMod 13) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [GaloisField.finrank 13 (by decide)]
    simp)

noncomputable def directionIndex : Fin 14 ≃ Option (ZMod 13) :=
  Fintype.equivOfCardEq (by simp)

def directionVec : Option (ZMod 13) → Fin 2 → ZMod 13
  | none => ![0, 1]
  | some t => ![1, t]

lemma directionVec_ne (t : Option (ZMod 13)) : directionVec t ≠ 0 := by
  intro h
  cases t with
  | none => simpa [directionVec] using congrFun h 1
  | some t => simpa [directionVec] using congrFun h 0

lemma directionVec_disjoint {s t : Option (ZMod 13)} {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 12) (hb : 1 ≤ b) (hb' : b ≤ 12)
    (he : (a : ZMod 13) • directionVec s = (b : ZMod 13) • directionVec t) : s = t := by
  have ha0 : (a : ZMod 13) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hb0 : (b : ZMod 13) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t => simp [directionVec] at h0; exact (hb0 h0.symm).elim
  | some s =>
    cases t with
    | none => simp [directionVec] at h0; exact (ha0 h0).elim
    | some t =>
      simp [directionVec] at h0 h1
      rw [← h0] at h1
      exact congrArg some (mul_left_cancel₀ ha0 h1)

noncomputable def direction (i : Fin 14) : BaseField :=
  baseCoordinates.symm (directionVec (directionIndex i))

lemma direction_ne (i : Fin 14) : direction i ≠ 0 := by
  intro h
  have hh := congrArg baseCoordinates h
  simp [direction] at hh
  exact directionVec_ne _ hh

lemma direction_disjoint {i j : Fin 14} {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 12) (hb : 1 ≤ b) (hb' : b ≤ 12)
    (he : direction i * (a : BaseField) = direction j * (b : BaseField)) : i = j := by
  have hc (x : BaseField) (n : ℕ) :
      baseCoordinates (x * (n : BaseField)) = (n : ZMod 13) • baseCoordinates x := by
    simpa [Algebra.smul_def, mul_comm] using baseCoordinates.map_smul (n : ZMod 13) x
  apply directionIndex.injective
  apply directionVec_disjoint ha ha' hb hb'
  have hh := congrArg baseCoordinates he
  simpa only [hc, direction, LinearEquiv.apply_symm_apply] using hh

end GirFive
