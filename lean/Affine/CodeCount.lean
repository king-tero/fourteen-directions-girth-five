import Affine.Codes

namespace GirFive.Labels

variable {F K : Type} [Field F] [Field K] [CharP K 13] [Finite F] (L : Labels F K)

private theorem rootLabel_injective :
    Function.Injective (fun i : Fin 9 => (valK i.val : K)) := by
  intro i j h
  apply Fin.ext
  have hn : i.val + 1 = j.val + 1 :=
    CharP.natCast_injOn_Iio K 13 (by change i.val + 1 < 13; omega)
      (by change j.val + 1 < 13; omega) h
  omega

private noncomputable def removedEquiv :
    (Σ i : Fin 9, L.fibre (valK i.val)) ≃ ↥(L.rootsᶜ) := by
  classical
  refine Equiv.ofBijective
    (fun x => ⟨x.2.val⁻¹, ?_⟩) ?_
  · change ¬ ¬ ∃ i : Fin 9, L.label (x.2.val⁻¹)⁻¹ = valK i.val
    exact not_not_intro ⟨x.1, by simpa using x.2.property⟩
  · constructor
    · rintro ⟨i, u⟩ ⟨j, v⟩ h
      have huv : u.val = v.val := by
        have hh := congrArg (fun z : ↥(L.rootsᶜ) => z.val⁻¹) h
        simpa using hh
      have hij : i = j := rootLabel_injective (by
        change (valK i.val : K) = valK j.val
        rw [← u.property, ← v.property, huv])
      subst j
      congr 1
      exact Subtype.ext huv
    · rintro ⟨a, ha⟩
      have hex : ∃ i : Fin 9, L.label a⁻¹ = valK i.val := by
        simpa [roots] using ha
      rcases hex with ⟨i, hi⟩
      refine ⟨⟨i, ⟨a⁻¹, hi⟩⟩, ?_⟩
      apply Subtype.ext
      simp

theorem card_roots : Nat.card L.roots * 169 = 160 * Nat.card F := by
  classical
  have hsplit : Nat.card L.roots + Nat.card ↥(L.rootsᶜ) = Nat.card F := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl L.roots)
  have hbad : Nat.card ↥(L.rootsᶜ) * 169 = 9 * Nat.card F := by
    rw [← Nat.card_congr (removedEquiv L), Nat.card_sigma, Finset.sum_mul]
    simp only [fibre, L.uniform, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  nlinarith

theorem card_code : Nat.card L.Code * 169^2 = 420 * Nat.card F ^ 2 := by
  classical
  have hallowed : Fintype.card Allowed = 30 := by decide
  have hc (c : K) : Nat.card (L.fibre c) = Nat.card (L.fibre 0) := by
    have h1 := L.uniform c
    have h0 := L.uniform 0
    change Nat.card (L.fibre c) * 169 = Nat.card F at h1
    change Nat.card (L.fibre 0) * 169 = Nat.card F at h0
    omega
  have hcode : Nat.card L.Code = 420 * Nat.card (L.fibre 0) ^ 2 := by
    change Nat.card (Fin 14 × (Σ ij : Allowed,
      L.fibre (valK ij.val.1.val) × L.fibre (valK ij.val.2.val))) = _
    simp only [Nat.card_prod, Nat.card_sigma, hc]
    norm_num [Nat.card_eq_fintype_card, hallowed, pow_two]
    ring
  rw [hcode]
  calc
    (420 * Nat.card (L.fibre 0) ^ 2) * 169 ^ 2 =
        420 * (Nat.card (L.fibre 0) * 169) ^ 2 := by ring
    _ = 420 * Nat.card F ^ 2 := by rw [L.uniform]

end GirFive.Labels
