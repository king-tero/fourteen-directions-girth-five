import Affine.Directions

namespace GirFive

abbrev LabelExtension (h : ℕ) := FiniteField.Extension BaseField 13 (h + 1)

lemma baseField_card : Nat.card BaseField = 169 := by
  rw [GaloisField.card 13 2 (by decide)]
  norm_num

lemma labelExtension_card (h : ℕ) : Nat.card (LabelExtension h) = 169 ^ (h + 1) := by
  rw [FiniteField.natCard_extension, baseField_card]

noncomputable def extensionCoordinates (h : ℕ) :
    LabelExtension h ≃ₗ[BaseField] (Fin (h + 1) → BaseField) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [FiniteField.finrank_extension]
    simp)

noncomputable def labelLinear (h : ℕ) : LabelExtension h →ₗ[BaseField] BaseField :=
  { toFun := fun x => extensionCoordinates h x 0
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }

noncomputable def labelFiberEquiv (h : ℕ) (c : BaseField) :
    {x : LabelExtension h // labelLinear h x = c} ≃ (Fin h → BaseField) where
  toFun x i := extensionCoordinates h x i.succ
  invFun f := ⟨(extensionCoordinates h).symm (Fin.cons c f), by simp [labelLinear]⟩
  left_inv x := by
    apply Subtype.ext
    apply (extensionCoordinates h).injective
    simp only [LinearEquiv.apply_symm_apply]
    have hx : extensionCoordinates h x 0 = c := by
      simpa [labelLinear] using x.property
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx.symm
    · simp
  right_inv f := by
    funext i
    simp

noncomputable def fieldLabels (h : ℕ) : Labels (LabelExtension h) BaseField where
  label := (labelLinear h).toAddMonoidHom
  factor i := algebraMap BaseField (LabelExtension h) (direction i)
  dir := direction
  fac_ne i := by
    intro he
    apply direction_ne i
    apply (algebraMap BaseField (LabelExtension h)).injective
    simpa using he
  dir_ne := direction_ne
  equivariant i x := by
    change labelLinear h (algebraMap BaseField (LabelExtension h) (direction i) * x) =
      direction i * labelLinear h x
    simpa [Algebra.smul_def] using (labelLinear h).map_smul (direction i) x
  disjoint := direction_disjoint
  uniform c := by
    change Nat.card {x : LabelExtension h // labelLinear h x = c} * 169 = _
    rw [Nat.card_congr (labelFiberEquiv h c), Nat.card_fun, Nat.card_fin,
      baseField_card, labelExtension_card, pow_succ]

theorem labels_exist (h : ℕ) :
    ∃ (F K : Type) (instF : Field F) (instK : Field K),
      letI := instF
      letI := instK
      ∃ (instChar : CharP K 13) (_ : Finite F),
        letI := instChar
        Nat.card F = 169 ^ (h + 1) ∧ Nonempty (Labels F K) := by
  refine ⟨LabelExtension h, BaseField, inferInstance, inferInstance, inferInstance,
    inferInstance, labelExtension_card h, ⟨fieldLabels h⟩⟩

end GirFive
