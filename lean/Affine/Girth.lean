import Affine.Pattern

namespace GirFive.Pattern

variable {F : Type} [Field F] (P : Pattern F)

private theorem root_left_ne {x y : F} (h : (x,y) ∈ P.arcs) (a : P.roots) :
    a.val ≠ P.left x := by
  intro e
  apply P.left_out h
  exact e ▸ a.property

private theorem root_right_ne {x y : F} (h : (x,y) ∈ P.arcs) (a : P.roots) :
    a.val ≠ -P.right y := by
  intro e
  apply P.right_out h
  exact e ▸ a.property

private theorem right_ne_zero {x y : F} (h : (x,y) ∈ P.arcs) : P.right y ≠ 0 := by
  intro e
  apply P.right_out h
  simpa [e] using P.zero_mem

private theorem left_ne_zero {x y : F} (h : (x,y) ∈ P.arcs) : P.left x ≠ 0 := by
  intro e
  apply P.left_out h
  simpa [e] using P.zero_mem

private theorem eq_of_mul_sub {a x y : F} (ha : a ≠ 0) (h : a * (x-y) = 0) : x = y := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

private theorem triangle_leaf {x y z s t u : F}
    (hxy : P.graph.Adj (Sum.inr x,s) (Sum.inr y,t))
    (hyz : P.graph.Adj (Sum.inr y,t) (Sum.inr z,u))
    (hzx : P.graph.Adj (Sum.inr z,u) (Sum.inr x,s)) : False := by
  simp only [graph, Step] at hxy hyz hzx
  rcases hxy with hxy | hyx <;> rcases hyz with hyz | hzy <;> rcases hzx with hzx | hxz
  all_goals first | exact P.no_chain hxy.1 hyz.1 | exact P.no_chain hyz.1 hzx.1 |
    exact P.no_chain hzx.1 hxy.1 | exact P.no_chain hyx.1 hxz.1 |
    exact P.no_chain hxz.1 hzy.1 | exact P.no_chain hzy.1 hyx.1

private theorem triangle_root {a : P.roots} {x y s t u : F}
    (hax : P.graph.Adj (Sum.inl a,s) (Sum.inr x,t))
    (hxy : P.graph.Adj (Sum.inr x,t) (Sum.inr y,u))
    (hya : P.graph.Adj (Sum.inr y,u) (Sum.inl a,s)) : False := by
  simp only [graph, Step, or_false, false_or] at hax hxy hya
  rcases hxy with hxy | hyx
  · apply P.triangle hxy.1 a.property
    linear_combination -hxy.2 + hya - hax
  · apply P.triangle hyx.1 a.property
    linear_combination -hyx.2 + hax - hya

private theorem common_roots {a b : P.roots} {s t : F} {u v : P.Vertex}
    (hne : ((Sum.inl a,s) : P.Vertex) ≠ (Sum.inl b,t))
    (hau : P.graph.Adj (Sum.inl a,s) u)
    (hbu : P.graph.Adj (Sum.inl b,t) u)
    (hav : P.graph.Adj (Sum.inl a,s) v)
    (hbv : P.graph.Adj (Sum.inl b,t) v) : u = v := by
  rcases u with ⟨c|x,h⟩ <;> rcases v with ⟨d|y,i⟩ <;>
    simp [graph, Step] at hau hbu hav hbv
  have hab : a.val ≠ b.val := by
    intro e
    have hab : a = b := Subtype.ext e
    have hst : s = t := by
      rw [e] at hau
      linear_combination hbu - hau
    exact hne (by simp [hab,hst])
  have hxy : x = y := eq_of_mul_sub (sub_ne_zero.mpr hab) (by
    linear_combination -hau + hbu + hav - hbv)
  have hhi : h = i := by
    rw [hxy] at hau
    linear_combination hau - hav
  simp [hxy,hhi]

private theorem slope_unique {x y s t h i a b : F} (hne : x ≠ y)
    (h₁ : s-h=a*x) (h₂ : t-h=a*y) (h₃ : s-i=b*x) (h₄ : t-i=b*y) :
    a=b ∧ h=i := by
  have hab : a=b := eq_of_mul_sub (sub_ne_zero.mpr hne) (by
    linear_combination -h₁ + h₂ + h₃ - h₄)
  subst b
  exact ⟨rfl, by linear_combination -h₁ + h₃⟩

private theorem common_root_leaf {a : P.roots} {x s t : F} {u v : P.Vertex}
    (hau : P.graph.Adj (Sum.inl a,s) u)
    (hxu : P.graph.Adj (Sum.inr x,t) u)
    (hav : P.graph.Adj (Sum.inl a,s) v)
    (hxv : P.graph.Adj (Sum.inr x,t) v) : u=v := by
  rcases u with ⟨c|z,h⟩ <;> rcases v with ⟨e|w,i⟩ <;>
    simp [graph, Step] at hau hxu hav hxv
  have hzw : z=w := by
    rcases hxu with hz | hz <;> rcases hxv with hw | hw
    · exact eq_of_mul_sub (sub_ne_zero.mpr (P.root_left_ne hz.1 a)) (by
        linear_combination -hau + hz.2 + hav - hw.2)
    · exact False.elim (P.no_chain hw.1 hz.1)
    · exact False.elim (P.no_chain hz.1 hw.1)
    · have hz' : t-h=P.right x*z := hz.2.trans (P.compatible hz.1)
      have hw' : t-i=P.right x*w := hw.2.trans (P.compatible hw.1)
      have hn : a.val + P.right x ≠ 0 := by
        intro he
        apply P.root_right_ne hz.1 a
        linear_combination he
      exact eq_of_mul_sub hn (by linear_combination -hau - hz' + hav + hw')
  have hhi : h=i := by
    rw [hzw] at hau
    linear_combination hau-hav
  simp [hzw,hhi]

private theorem same_column {x s t : F} {u : P.Vertex}
    (h₁ : P.graph.Adj (Sum.inr x,s) u)
    (h₂ : P.graph.Adj (Sum.inr x,t) u) : s=t := by
  rcases u with ⟨a|y,h⟩ <;> simp [graph, Step] at h₁ h₂
  · linear_combination h₁-h₂
  · rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · linear_combination -h₁.2+h₂.2
    · exact False.elim (P.no_chain h₂.1 h₁.1)
    · exact False.elim (P.no_chain h₁.1 h₂.1)
    · linear_combination h₁.2-h₂.2

private theorem root_internal_impossible {a : P.roots} {x y s t h z i : F}
    (hne : x ≠ y) (h₁ : s-h=a.val*x) (h₂ : t-h=a.val*y)
    (h₃ : P.graph.Adj (Sum.inr x,s) (Sum.inr z,i))
    (h₄ : P.graph.Adj (Sum.inr y,t) (Sum.inr z,i)) : False := by
  simp [graph, Step] at h₃ h₄
  rcases h₃ with hz | hz <;> rcases h₄ with hw | hw
  · have hz' : s-i=(-P.right z)*x := by
      have hc := P.compatible hz.1
      linear_combination -hz.2-hc
    have hw' : t-i=(-P.right z)*y := by
      have hc := P.compatible hw.1
      linear_combination -hw.2-hc
    have he := (slope_unique hne h₁ h₂ hz' hw').1
    exact P.root_right_ne hz.1 a he
  · exact P.no_chain hz.1 hw.1
  · exact P.no_chain hw.1 hz.1
  · have he := (slope_unique hne h₁ h₂ hz.2 hw.2).1
    exact P.root_left_ne hz.1 a he

private theorem common_leaves {x y s t : F} {u v : P.Vertex}
    (hne : ((Sum.inr x,s) : P.Vertex) ≠ (Sum.inr y,t))
    (hxu : P.graph.Adj (Sum.inr x,s) u)
    (hyu : P.graph.Adj (Sum.inr y,t) u)
    (hxv : P.graph.Adj (Sum.inr x,s) v)
    (hyv : P.graph.Adj (Sum.inr y,t) v) : u=v := by
  have hxy : x ≠ y := by
    intro he
    subst y
    have hst := P.same_column hxu hyu
    exact hne (by simp [hst])
  rcases u with ⟨a|z,h⟩ <;> rcases v with ⟨b|w,i⟩
  · simp [graph, Step] at hxu hyu hxv hyv
    obtain ⟨hab,hhi⟩ := slope_unique hxy hxu hyu hxv hyv
    have he : a=b := Subtype.ext hab
    simp [he,hhi]
  · have h₁ : s-h=a.val*x := by simpa [graph,Step] using hxu
    have h₂ : t-h=a.val*y := by simpa [graph,Step] using hyu
    exact False.elim (P.root_internal_impossible hxy h₁ h₂ hxv hyv)
  · have h₁ : s-i=b.val*x := by simpa [graph,Step] using hxv
    have h₂ : t-i=b.val*y := by simpa [graph,Step] using hyv
    exact False.elim (P.root_internal_impossible hxy h₁ h₂ hxu hyu)
  · simp [graph, Step] at hxu hyu hxv hyv
    rcases hxu with hz | hz <;> rcases hyu with hy | hy <;>
      rcases hxv with hw | hw <;> rcases hyv with hv | hv
    all_goals first
      | exact False.elim (P.no_chain hy.1 hz.1)
      | exact False.elim (P.no_chain hz.1 hy.1)
      | exact False.elim (P.no_chain hv.1 hw.1)
      | exact False.elim (P.no_chain hw.1 hv.1)
      | exact False.elim (P.no_chain hw.1 hz.1)
      | exact False.elim (P.no_chain hz.1 hw.1)
      | skip
    · have hz' : s-h=(-P.right z)*x := by
        have hc := P.compatible hz.1
        linear_combination -hz.2-hc
      have hy' : t-h=(-P.right z)*y := by
        have hc := P.compatible hy.1
        linear_combination -hy.2-hc
      have hw' : s-i=(-P.right w)*x := by
        have hc := P.compatible hw.1
        linear_combination -hw.2-hc
      have hv' : t-i=(-P.right w)*y := by
        have hc := P.compatible hv.1
        linear_combination -hv.2-hc
      obtain ⟨he,hhi⟩ := slope_unique hxy hz' hy' hw' hv'
      have hzw : z=w := eq_of_mul_sub (P.left_ne_zero hz.1) (by
        have hc := P.compatible hz.1
        have hd := P.compatible hw.1
        linear_combination hc-hd-x*he)
      simp [hzw,hhi]
    · obtain ⟨he,hhi⟩ := slope_unique hxy hz.2 hy.2 hw.2 hv.2
      have hzw : z=w := eq_of_mul_sub (P.right_ne_zero hz.1) (by
        have hc := P.compatible hz.1
        have hd := P.compatible hw.1
        linear_combination -hc+hd+x*he)
      simp [hzw,hhi]

theorem shortFree : ShortFree P.graph := by
  constructor
  · intro u v w huv hvw hwu
    rcases u with ⟨a|x,s⟩ <;> rcases v with ⟨b|y,t⟩ <;> rcases w with ⟨c|z,h⟩
    all_goals first
      | exact P.triangle_root huv hvw hwu
      | exact P.triangle_root hvw hwu huv
      | exact P.triangle_root hwu huv hvw
      | exact P.triangle_leaf huv hvw hwu
      | simp [graph, Step] at huv hvw hwu
  · intro x y u v hne hxu hyu hxv hyv
    rcases x with ⟨a|x,s⟩ <;> rcases y with ⟨b|y,t⟩
    · exact P.common_roots hne hxu hyu hxv hyv
    · exact P.common_root_leaf hxu hyu hxv hyv
    · exact P.common_root_leaf hyu hxu hyv hxv
    · exact P.common_leaves hne hxu hyu hxv hyv

end GirFive.Pattern
