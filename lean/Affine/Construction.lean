import Affine.Codes
import Affine.Pattern

/-! The affine matching pattern attached to fourteen directions. -/

namespace GirFive.Labels

noncomputable section

variable {F K : Type} [Field F] [Field K] [CharP K 13] (L : Labels F K)

private theorem small_ne (i : ℕ) (hi : i < 12) : (valK i : K) ≠ 0 := by
  intro h
  have hc : ((i + 1 : ℕ) : K) = ((0 : ℕ) : K) := h.trans Nat.cast_zero.symm
  have := CharP.natCast_injOn_Iio K 13 (show i + 1 < 13 by omega)
    (show 0 < 13 by decide) hc
  omega

private theorem small_inj {i j : Fin 6} (h : (valK i.val : K) = valK j.val) : i = j := by
  have := CharP.natCast_injOn_Iio K 13 (show i.val + 1 < 13 by omega)
    (show j.val + 1 < 13 by omega) h
  omega

private theorem neg_val (i : Fin 6) : -(valK i.val : K) = ↑(12 - i.val : ℕ) := by
  rw [neg_eq_iff_add_eq_zero, valK, ← Nat.cast_add, show i.val + 1 + (12 - i.val) = 13 by omega]
  exact CharP.cast_eq_zero K 13

private theorem dir_eq {i j : Fin 14} {a b : Fin 6}
    (h : L.dir i * valK a.val = L.dir j * valK b.val) : i = j :=
  L.disjoint (a := a.val + 1) (b := b.val + 1) (by omega) (by omega) (by omega) (by omega) h

private theorem dir_not_neg {i j : Fin 14} {a b : Fin 6} :
    -(L.dir i * valK a.val) ≠ L.dir j * valK b.val := by
  intro h
  rw [← mul_neg, neg_val] at h
  have hij := L.disjoint (a := 12 - a.val) (b := b.val + 1)
    (by omega) (by omega) (by omega) (by omega) h
  subst j
  have := CharP.natCast_injOn_Iio K 13 (show 12 - a.val < 13 by omega)
    (show b.val + 1 < 13 by omega) (mul_left_cancel₀ (L.dir_ne i) h)
  omega

private def tagged (x : F) (i : Fin 14) : Prop :=
  ∃ a : Fin 6, L.label x⁻¹ = L.dir i * valK a.val

private def index (x : F) : Fin 14 := by
  classical
  exact if h : ∃ i, L.tagged x i then h.choose else 0

private theorem index_of {x : F} {i : Fin 14} (h : L.tagged x i) : L.index x = i := by
  have ex : ∃ j, L.tagged x j := ⟨i, h⟩
  rw [index, dite_eq_left ex]
  obtain ⟨a, ha⟩ := ex.choose_spec
  obtain ⟨b, hb⟩ := h
  exact L.dir_eq (ha.symm.trans hb)

private theorem tagged_inv (i : Fin 14) {a : Fin 6} (u : L.fibre (valK a.val)) :
    L.tagged (L.factor i * u.val)⁻¹ i :=
  ⟨a, by rw [inv_inv, L.equivariant, u.property]⟩

theorem encode_injective : Function.Injective L.encode := by
  rintro ⟨i, ij, u, v⟩ ⟨i', ij', u', v'⟩ h
  simp only [encode, Prod.mk.injEq, neg_inj, inv_inj] at h
  have ha := congrArg L.label h.1
  rw [L.equivariant, L.equivariant, u.property, u'.property] at ha
  have e := L.dir_eq ha
  subst i'
  have hu := mul_left_cancel₀ (L.fac_ne i) h.1
  have hv := mul_left_cancel₀ (L.fac_ne i) h.2
  have hij : ij = ij' := Subtype.ext (Prod.ext
    (small_inj (u.property.symm.trans ((congrArg L.label hu).trans u'.property)))
    (small_inj (v.property.symm.trans ((congrArg L.label hv).trans v'.property))))
  subst ij'
  rw [show u = u' from Subtype.ext hu, show v = v' from Subtype.ext hv]

private theorem fibre_ne {a : Fin 6} (u : L.fibre (valK a.val)) : u.val ≠ 0 := by
  intro h
  exact small_ne _ (by omega) (u.property.symm.trans (by rw [h, map_zero]))

private def slope (x : F) := L.factor (L.index x) * x

private theorem slope_at (i : Fin 14) {a : Fin 6} (u : L.fibre (valK a.val)) :
    L.slope (L.factor i * u.val)⁻¹ = u.val⁻¹ := by
  rw [slope, L.index_of (L.tagged_inv i u), mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (L.fac_ne i), one_mul]

private theorem not_root {a : Fin 6} (u : L.fibre (valK a.val)) : u.val⁻¹ ∉ L.roots :=
  fun h => h ⟨⟨a.val, by omega⟩, by rw [inv_inv]; exact u.property⟩

private theorem skew {x y z : F} (h : (x,y) ∈ L.arcs) (h' : (y,z) ∈ L.arcs) : False := by
  obtain ⟨⟨i, ij, u, v⟩, he⟩ := h
  obtain ⟨⟨j, ij', u', v'⟩, he'⟩ := h'
  have e := congrArg (fun (x : F) => L.label x⁻¹)
    ((congrArg Prod.snd he).trans (congrArg Prod.fst he').symm)
  simp only [encode, inv_neg, inv_inv, map_neg, L.equivariant, v.property, u'.property] at e
  exact L.dir_not_neg e

private theorem triangle_aux {a μ u v : F} (hm : μ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : u⁻¹ * (-(μ * v)⁻¹) = a * (-(μ * v)⁻¹ - (μ * u)⁻¹)) :
    a⁻¹ = u + v := by
  have h : a * (u + v) = 1 := by
    field_simp at he
    linear_combination he
  exact inv_eq_of_mul_eq_one_right h

/-- The incidence matchings, with thirty pairs of labels on each direction. -/
def pattern : Pattern F where
  roots := L.roots
  arcs := L.arcs
  left := L.slope
  right := fun y => -L.slope (-y)
  zero_mem := by
    rintro ⟨i, hi⟩
    rw [inv_zero, map_zero] at hi
    exact small_ne _ (by omega) hi.symm
  no_chain := L.skew
  left_out := by
    rintro x y ⟨⟨i, ij, u, v⟩, he⟩
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [L.slope_at i u]
    exact L.not_root u
  right_out := by
    rintro x y ⟨⟨i, ij, u, v⟩, he⟩
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [neg_neg, neg_neg, L.slope_at i v]
    exact L.not_root v
  compatible := by
    rintro x y ⟨⟨i, ij, u, v⟩, he⟩
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [neg_neg, L.slope_at i u, L.slope_at i v, mul_inv, mul_inv]
    ring
  triangle := by
    rintro x y a ⟨⟨i, ij, u, v⟩, he⟩ ha h
    simp only [encode, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [L.slope_at i u] at h
    have e := triangle_aux (L.fac_ne i) (L.fibre_ne u) (L.fibre_ne v) h
    have hsum := ij.property
    refine ha ⟨⟨ij.val.1.val + ij.val.2.val + 1, by omega⟩, ?_⟩
    rw [e, map_add, u.property, v.property, valK, valK, valK, ← Nat.cast_add]
    congr 1
    change _ = ij.val.1.val + ij.val.2.val + 1 + 1
    omega

end

end GirFive.Labels
