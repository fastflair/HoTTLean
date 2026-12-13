module

public import HoTTLean.Groupoids.UHom
public import HoTTLean.Groupoids.FiniteTypes
public import HoTTLean.Groupoids.NatType
public import HoTTLean.Model.Unstructured.Interpretation

/-!
# 1-Truncation (Groupoid) Semantics in `GroupoidModel`

In the groupoid model, the identity type `Id A a b` of any family of groupoids `A`
is a family of *discrete* groupoids `Discrete (a ⟶ b)`. Consequently:
* Morphisms in `Id A a b` are equalities (subsingletons).
* The iterated identity type `Id (Id A a b) p q` is a family of *subsingleton*
  discrete groupoids.
* Therefore any two semantic terms `r, s : Γ ⟶ U.Tm` inhabiting `Id (Id A a b) p q`
  are **strictly equal** (`r = s`), and `refl r` witnesses `Id (Id (Id A a b) p q) r s`.

This yields a `sorry`-free semantic witness for the 1-truncation / groupoid axiom
`∀ (A : Type) (a b : A) (p q : Id A a b) (r s : Id p q), Id r s` in `GroupoidModel.uHomSeq`.
-/

@[expose] public section

universe v u

noncomputable section

open CategoryTheory

namespace FunctorOperation

set_option backward.isDefEq.respectTransparency false in
/-- Any two morphisms `r0, r1 : Γ ⥤ PGrpd` inhabiting an iterated identity type
`Id (Id A a b) p q` are strictly equal, because each fiber of `Id (Id A a b) p q`
is a discrete groupoid on a subsingleton hom-set. -/
theorem eq_of_tp_eq_id_id
    {Γ : Type u} [Groupoid.{u} Γ]
    {A : Γ ⥤ Grpd.{v, v}}
    {a0 a1 : Γ ⥤ PGrpd.{v, v}}
    (a0_tp : a0 ⋙ PGrpd.forgetToGrpd = A)
    (a1_tp : a1 ⋙ PGrpd.forgetToGrpd = A)
    {p0 p1 : Γ ⥤ PGrpd.{v, v}}
    (p0_tp : p0 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id a0_tp a1_tp)
    (p1_tp : p1 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id a0_tp a1_tp)
    {r0 r1 : Γ ⥤ PGrpd.{v, v}}
    (r0_tp : r0 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id p0_tp p1_tp)
    (r1_tp : r1 ⋙ PGrpd.forgetToGrpd = FunctorOperation.Id p0_tp p1_tp) :
    r0 = r1 := by
  have hobj : ∀ x : Γ, PGrpd.objFiber' r0_tp x = PGrpd.objFiber' r1_tp x := by
    intro x
    apply Discrete.ext
    apply eq_of_heq
    apply Discrete.Hom.hext <;> rfl
  apply PGrpd.Functor.hext
  · exact r0_tp.trans r1_tp.symm
  · intro x
    exact (PGrpd.objFiber'_heq r0_tp).symm.trans <|
      (heq_of_eq (hobj x)).trans (PGrpd.objFiber'_heq r1_tp)
  · intro x y f
    refine (PGrpd.mapFiber'_heq r0_tp f).symm.trans ?_
    refine HEq.trans ?_ (PGrpd.mapFiber'_heq r1_tp f)
    apply Discrete.Hom.hext
    · rfl
    · rw [hobj x]
    · rw [hobj y]

end FunctorOperation

namespace GroupoidModel

open Model.UnstructuredUniverse

namespace UId

/-- In `GroupoidModel.U.{v}`, any two semantic terms `r0, r1` inhabiting an iterated
identity type `Id (Id A a b) p q` are strictly equal. -/
theorem eq_of_tp_eq_id_id
    {Γ : Ctx.{max u (v + 1)}}
    {A : Γ ⟶ U.{v, max u (v + 1)}.Ty}
    {a0 a1 : Γ ⟶ U.{v, max u (v + 1)}.Tm}
    (a0_tp : a0 ≫ U.tp = A) (a1_tp : a1 ≫ U.tp = A)
    {p0 p1 : Γ ⟶ U.{v, max u (v + 1)}.Tm}
    (p0_tp : p0 ≫ U.tp = UId.Id a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ U.tp = UId.Id a0 a1 a0_tp a1_tp)
    {r0 r1 : Γ ⟶ U.{v, max u (v + 1)}.Tm}
    (r0_tp : r0 ≫ U.tp = UId.Id p0 p1 p0_tp p1_tp)
    (r1_tp : r1 ≫ U.tp = UId.Id p0 p1 p0_tp p1_tp) :
    r0 = r1 := by
  apply toCoreAsSmallEquiv.injective
  have hp0 : toCoreAsSmallEquiv p0 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) := by
    simpa [UId.Id] using pt_tp p0 p0_tp
  have hp1 : toCoreAsSmallEquiv p1 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) := by
    simpa [UId.Id] using pt_tp p1 p1_tp
  have hr0 : toCoreAsSmallEquiv r0 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id hp0 hp1 := by
    simpa [UId.Id] using pt_tp r0 r0_tp
  have hr1 : toCoreAsSmallEquiv r1 ⋙ PGrpd.forgetToGrpd =
      FunctorOperation.Id hp0 hp1 := by
    simpa [UId.Id] using pt_tp r1 r1_tp
  exact FunctorOperation.eq_of_tp_eq_id_id (pt_tp a0 a0_tp) (pt_tp a1 a1_tp) hp0 hp1 hr0 hr1

end UId

/-- In `GroupoidModel.uHomSeq`, any two semantic terms `r0, r1` at level `0`
inhabiting an iterated identity type `Id (Id A a b) p q` are strictly equal. -/
theorem uHomSeq_eq_of_tp_eq_id_id_zero
    {Γ : Ctx.{4}}
    {A : Γ ⟶ uHomSeq[0].Ty}
    {a0 a1 : Γ ⟶ uHomSeq[0].Tm}
    (a0_tp : a0 ≫ uHomSeq[0].tp = A) (a1_tp : a1 ≫ uHomSeq[0].tp = A)
    {p0 p1 : Γ ⟶ uHomSeq[0].Tm}
    (p0_tp : p0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    {r0 r1 : Γ ⟶ uHomSeq[0].Tm}
    (r0_tp : r0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp)
    (r1_tp : r1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp) :
    r0 = r1 :=
  UId.eq_of_tp_eq_id_id.{0, 4} a0_tp a1_tp p0_tp p1_tp r0_tp r1_tp

/-- Semantic `refl` witness of `Id (Id (Id A a b) p q) r0 r1` at level `0` in `uHomSeq`. -/
theorem uHomSeq_refl_id_id_tp_zero
    {Γ : Ctx.{4}}
    {A : Γ ⟶ uHomSeq[0].Ty}
    {a0 a1 : Γ ⟶ uHomSeq[0].Tm}
    (a0_tp : a0 ≫ uHomSeq[0].tp = A) (a1_tp : a1 ≫ uHomSeq[0].tp = A)
    {p0 p1 : Γ ⟶ uHomSeq[0].Tm}
    (p0_tp : p0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    (p1_tp : p1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id a0 a1 a0_tp a1_tp)
    {r0 r1 : Γ ⟶ uHomSeq[0].Tm}
    (r0_tp : r0 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp)
    (r1_tp : r1 ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id p0 p1 p0_tp p1_tp) :
    (uHomSeq.idIntro 0).refl r0 r0_tp ≫ uHomSeq[0].tp =
      (uHomSeq.idIntro 0).Id r0 r1 r0_tp r1_tp := by
  have h : r0 = r1 := uHomSeq_eq_of_tp_eq_id_id_zero a0_tp a1_tp p0_tp p1_tp r0_tp r1_tp
  subst h
  exact (uHomSeq.idIntro 0).refl_tp r0 r0_tp

/-! ## Closed semantic witness for `isGrpd₀_all` in `GroupoidModel.uHomSeq` -/

section IsGrpdAll

open ChosenTerminal

/-- The syntactic normal-form type of `isGrpd₀_all`:
`∀ (A : Type) (a b : A) (p q : Id A a b) (r s : Id (Id A a b) p q), Id (Id (Id A a b) p q) r s`. -/
def isGrpd₀AllExpr (χ : Type*) : SynthLean.Expr χ :=
  .pi 1 0 (.univ 0) <|
    .pi 0 0 (.el (.bvar 0)) <|
      .pi 0 0 (.el (.bvar 1)) <|
        .pi 0 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) <|
          .pi 0 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) <|
            .pi 0 0 (.Id (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) <|
              .pi 0 0 (.Id (.Id (.el (.bvar 5)) (.bvar 4) (.bvar 3)) (.bvar 2) (.bvar 1)) <|
                .Id (.Id (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)

namespace IsGrpdAllCtx

abbrev Γ₀ : uHomSeq.CObj := uHomSeq.nilCObj
abbrev A₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.homSucc 0).wkU Γ₀.1

abbrev Γ₁ : uHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) A₀
abbrev vA₁ : Γ₁.1 ⟶ uHomSeq[1].Tm := uHomSeq[1].var A₀
lemma vA₁_tp : vA₁ ≫ uHomSeq[1].tp = (uHomSeq.homSucc 0).wkU Γ₁.1 :=
  (uHomSeq[1].var_tp A₀).trans ((uHomSeq.homSucc 0).comp_wkU _)
abbrev A₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := uHomSeq.el (by get_elem_tactic) vA₁ vA₁_tp

abbrev Γ₂ : uHomSeq.CObj := Γ₁.snoc (by get_elem_tactic) A₁
abbrev a₂ : Γ₂.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var A₁
abbrev A₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := uHomSeq[0].disp A₁ ≫ A₁
lemma a₂_tp : a₂ ≫ uHomSeq[0].tp = A₂ := uHomSeq[0].var_tp A₁

abbrev Γ₃ : uHomSeq.CObj := Γ₂.snoc (by get_elem_tactic) A₂
abbrev d₃ : Γ₃.1 ⟶ Γ₂.1 := uHomSeq[0].disp A₂
abbrev a₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := d₃ ≫ a₂
abbrev b₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var A₂
abbrev A₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := d₃ ≫ A₂
lemma a₃_tp : a₃ ≫ uHomSeq[0].tp = A₃ := by rw [Category.assoc, a₂_tp]
lemma b₃_tp : b₃ ≫ uHomSeq[0].tp = A₃ := uHomSeq[0].var_tp A₂
abbrev I₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id a₃ b₃ a₃_tp b₃_tp

abbrev Γ₄ : uHomSeq.CObj := Γ₃.snoc (by get_elem_tactic) I₃
abbrev d₄ : Γ₄.1 ⟶ Γ₃.1 := uHomSeq[0].disp I₃
abbrev p₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var I₃
abbrev I₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := d₄ ≫ I₃
lemma p₄_tp : p₄ ≫ uHomSeq[0].tp = I₄ := uHomSeq[0].var_tp I₃

abbrev Γ₅ : uHomSeq.CObj := Γ₄.snoc (by get_elem_tactic) I₄
abbrev d₅ : Γ₅.1 ⟶ Γ₄.1 := uHomSeq[0].disp I₄
abbrev p₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := d₅ ≫ p₄
abbrev q₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var I₄
abbrev I₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := d₅ ≫ I₄
lemma p₅_tp : p₅ ≫ uHomSeq[0].tp = I₅ := by rw [Category.assoc, p₄_tp]
lemma q₅_tp : q₅ ≫ uHomSeq[0].tp = I₅ := uHomSeq[0].var_tp I₄
abbrev J₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id p₅ q₅ p₅_tp q₅_tp

abbrev Γ₆ : uHomSeq.CObj := Γ₅.snoc (by get_elem_tactic) J₅
abbrev d₆ : Γ₆.1 ⟶ Γ₅.1 := uHomSeq[0].disp J₅
abbrev r₆ : Γ₆.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var J₅
abbrev J₆ : Γ₆.1 ⟶ uHomSeq[0].Ty := d₆ ≫ J₅
lemma r₆_tp : r₆ ≫ uHomSeq[0].tp = J₆ := uHomSeq[0].var_tp J₅

abbrev Γ₇ : uHomSeq.CObj := Γ₆.snoc (by get_elem_tactic) J₆
abbrev d₇ : Γ₇.1 ⟶ Γ₆.1 := uHomSeq[0].disp J₆
abbrev r₇ : Γ₇.1 ⟶ uHomSeq[0].Tm := d₇ ≫ r₆
abbrev s₇ : Γ₇.1 ⟶ uHomSeq[0].Tm := uHomSeq[0].var J₆
abbrev J₇ : Γ₇.1 ⟶ uHomSeq[0].Ty := d₇ ≫ J₆
lemma r₇_tp : r₇ ≫ uHomSeq[0].tp = J₇ := by rw [Category.assoc, r₆_tp]
lemma s₇_tp : s₇ ≫ uHomSeq[0].tp = J₇ := uHomSeq[0].var_tp J₆
abbrev K₇ : Γ₇.1 ⟶ uHomSeq[0].Ty := (uHomSeq.idIntro 0).Id r₇ s₇ r₇_tp s₇_tp

lemma refl_r₇_tp :
    (uHomSeq.idIntro 0).refl r₇ r₇_tp ≫ uHomSeq[0].tp = K₇ := by
  let σ : Γ₇.1 ⟶ Γ₅.1 := d₇ ≫ d₆
  let τ : Γ₇.1 ⟶ Γ₃.1 := σ ≫ d₅ ≫ d₄
  have ha : (τ ≫ a₃) ≫ uHomSeq[0].tp = τ ≫ A₃ := by rw [Category.assoc, a₃_tp]
  have hb : (τ ≫ b₃) ≫ uHomSeq[0].tp = τ ≫ A₃ := by rw [Category.assoc, b₃_tp]
  have hI : σ ≫ I₅ = (uHomSeq.idIntro 0).Id (τ ≫ a₃) (τ ≫ b₃) ha hb := by
    rw [(uHomSeq.idIntro 0).Id_comp τ a₃ b₃ a₃_tp b₃_tp]
    dsimp only [σ, τ, I₅, I₄, I₃]
    simp only [Category.assoc]
  have hp : (σ ≫ p₅) ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (τ ≫ a₃) (τ ≫ b₃) ha hb := by
    rw [Category.assoc, p₅_tp, hI]
  have hq : (σ ≫ q₅) ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (τ ≫ a₃) (τ ≫ b₃) ha hb := by
    rw [Category.assoc, q₅_tp, hI]
  have hJ : J₇ = (uHomSeq.idIntro 0).Id (σ ≫ p₅) (σ ≫ q₅) hp hq := by
    have h1 := (uHomSeq.idIntro 0).Id_comp σ p₅ q₅ p₅_tp q₅_tp
    have h2 : J₇ = σ ≫ J₅ := by dsimp only [σ, J₇, J₆]; rw [Category.assoc]
    rw [h2, ← h1]
    congr 1
  have hr : r₇ ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ ≫ p₅) (σ ≫ q₅) hp hq :=
    r₇_tp.trans hJ
  have hs : s₇ ≫ uHomSeq[0].tp = (uHomSeq.idIntro 0).Id (σ ≫ p₅) (σ ≫ q₅) hp hq :=
    s₇_tp.trans hJ
  have hEq : r₇ = s₇ := uHomSeq_eq_of_tp_eq_id_id_zero ha hb hp hq hr hs
  have hK : K₇ = (uHomSeq.idIntro 0).Id r₇ r₇ r₇_tp r₇_tp := by
    dsimp only [K₇]
    congr 1
    exact hEq.symm
  rw [hK]
  exact (uHomSeq.idIntro 0).refl_tp r₇ r₇_tp

abbrev T₆ : Γ₆.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi K₇
abbrev T₅ : Γ₅.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₆
abbrev T₄ : Γ₄.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₅
abbrev T₃ : Γ₃.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₄
abbrev T₂ : Γ₂.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₃
abbrev T₁ : Γ₁.1 ⟶ uHomSeq[0].Ty := (uHomSeq.polyPi 0 0).Pi T₂
abbrev T₀ : Γ₀.1 ⟶ uHomSeq[1].Ty := (uHomSeq.polyPi 1 0).Pi T₁

abbrev w₆ : Γ₆.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam K₇ ((uHomSeq.idIntro 0).refl r₇ r₇_tp) refl_r₇_tp
abbrev w₅ : Γ₅.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₆ w₆ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₄ : Γ₄.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₅ w₅ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₃ : Γ₃.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₄ w₄ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₂ : Γ₂.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₃ w₃ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₁ : Γ₁.1 ⟶ uHomSeq[0].Tm := (uHomSeq.polyPi 0 0).lam T₂ w₂ ((uHomSeq.polyPi 0 0).lam_tp ..)
abbrev w₀ : Γ₀.1 ⟶ uHomSeq[1].Tm := (uHomSeq.polyPi 1 0).lam T₁ w₁ ((uHomSeq.polyPi 0 0).lam_tp ..)

theorem w₀_tp : w₀ ≫ uHomSeq[1].tp = T₀ :=
  (uHomSeq.polyPi 1 0).lam_tp ..

end IsGrpdAllCtx

/-- Closed semantic witness in `GroupoidModel.uHomSeq` for `isGrpd₀AllExpr`. -/
def isGrpd₀AllWitness : 𝟭_ Ctx.{4} ⟶ uHomSeq[1].Tm :=
  IsGrpdAllCtx.w₀

theorem isGrpd₀AllWitness_tp : isGrpd₀AllWitness ≫ uHomSeq[1].tp = IsGrpdAllCtx.T₀ :=
  IsGrpdAllCtx.w₀_tp

private lemma mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {l : Nat} (llen : l < uHomSeq.length + 1) (A : Γ.1 ⟶ uHomSeq[l].Ty) :
    uHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change uHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp [UHomSeq.ExtSeq.var]

private lemma mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {l l' n : Nat} {llen : l < uHomSeq.length + 1}
    (llen' : l' < uHomSeq.length + 1) (A : Γ.1 ⟶ uHomSeq[l'].Ty)
    {v : Γ.1 ⟶ uHomSeq[l].Tm} (hv : v ∈ I.ofTerm Γ l (.bvar n) llen) :
    uHomSeq[l'].disp A ≫ v ∈ I.ofTerm (Γ.snoc llen' A) l (.bvar (n + 1)) llen := by
  change uHomSeq[l'].disp A ≫ v ∈ (Γ.2.snoc llen' A).var llen (n + 1)
  change v ∈ Γ.2.var llen n at hv
  simp only [UHomSeq.ExtSeq.var, Part.bind_eq_bind, Part.pure_eq_some, Part.mem_bind_iff,
    Part.mem_some_iff]
  exact ⟨v, hv, rfl⟩

private lemma comp_vA₁_tp {Δ : Ctx.{4}} (σ : Δ ⟶ IsGrpdAllCtx.Γ₁.1) :
    (σ ≫ IsGrpdAllCtx.vA₁) ≫ uHomSeq[0 + 1].tp = (uHomSeq.homSucc 0).wkU Δ := by
  change (σ ≫ IsGrpdAllCtx.vA₁) ≫ uHomSeq[1].tp = _
  rw [Category.assoc, IsGrpdAllCtx.vA₁_tp, UHom.comp_wkU]

private lemma comp_A₁ {Δ : Ctx.{4}} (σ : Δ ⟶ IsGrpdAllCtx.Γ₁.1) :
    σ ≫ IsGrpdAllCtx.A₁ = uHomSeq.el (by get_elem_tactic) (σ ≫ IsGrpdAllCtx.vA₁) (comp_vA₁_tp σ) :=
  uHomSeq.comp_el (by get_elem_tactic) σ IsGrpdAllCtx.vA₁ IsGrpdAllCtx.vA₁_tp

private lemma mem_ofType_el_bvar {χ : Type*} (I : Interpretation χ uHomSeq)
    {Γ : uHomSeq.CObj} {n : Nat} {σ : Γ.1 ⟶ IsGrpdAllCtx.Γ₁.1}
    (hv : σ ≫ IsGrpdAllCtx.vA₁ ∈ I.ofTerm Γ 1 (.bvar n)) :
    σ ≫ IsGrpdAllCtx.A₁ ∈ I.ofType Γ 0 (.el (.bvar n)) :=
  I.mem_ofType_el.2 ⟨by get_elem_tactic, σ ≫ IsGrpdAllCtx.vA₁, hv, comp_vA₁_tp σ, comp_A₁ σ⟩

/-- `IsGrpdAllCtx.T₀` is the semantic interpretation of `isGrpd₀AllExpr` under any interpretation. -/
theorem T₀_mem_ofType {χ : Type*} (I : Interpretation χ uHomSeq) :
    IsGrpdAllCtx.T₀ ∈ I.ofType uHomSeq.nilCObj 1 (isGrpd₀AllExpr χ) := by
  open IsGrpdAllCtx in
  have hv₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := mem_ofTerm_bvar_zero I _ A₀
  have hv₂ : uHomSeq[0].disp A₁ ≫ vA₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := mem_ofTerm_bvar_succ I _ A₁ hv₁
  have hv₃ : (d₃ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := mem_ofTerm_bvar_succ I _ A₂ hv₂
  have hv₄ : (d₄ ≫ d₃ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₄ 1 (.bvar 3) := mem_ofTerm_bvar_succ I _ I₃ hv₃
  have hv₅ : (d₅ ≫ d₄ ≫ d₃ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₅ 1 (.bvar 4) := mem_ofTerm_bvar_succ I _ I₄ hv₄
  have hv₆ : (d₆ ≫ d₅ ≫ d₄ ≫ d₃ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₆ 1 (.bvar 5) := mem_ofTerm_bvar_succ I _ J₅ hv₅
  have hv₇ : (d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ d₃ ≫ uHomSeq[0].disp A₁) ≫ vA₁ ∈ I.ofTerm Γ₇ 1 (.bvar 6) := mem_ofTerm_bvar_succ I _ J₆ hv₆
  have ha₂ : a₂ ∈ I.ofTerm Γ₂ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ A₁
  have ha₃ : a₃ ∈ I.ofTerm Γ₃ 0 (.bvar 1) := mem_ofTerm_bvar_succ I _ A₂ ha₂
  have hb₃ : b₃ ∈ I.ofTerm Γ₃ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ A₂
  have ha₄ : d₄ ≫ a₃ ∈ I.ofTerm Γ₄ 0 (.bvar 2) := mem_ofTerm_bvar_succ I _ I₃ ha₃
  have hb₄ : d₄ ≫ b₃ ∈ I.ofTerm Γ₄ 0 (.bvar 1) := mem_ofTerm_bvar_succ I _ I₃ hb₃
  have hp₄ : p₄ ∈ I.ofTerm Γ₄ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ I₃
  have ha₅ : d₅ ≫ d₄ ≫ a₃ ∈ I.ofTerm Γ₅ 0 (.bvar 3) := mem_ofTerm_bvar_succ I _ I₄ ha₄
  have hb₅ : d₅ ≫ d₄ ≫ b₃ ∈ I.ofTerm Γ₅ 0 (.bvar 2) := mem_ofTerm_bvar_succ I _ I₄ hb₄
  have hp₅ : p₅ ∈ I.ofTerm Γ₅ 0 (.bvar 1) := mem_ofTerm_bvar_succ I _ I₄ hp₄
  have hq₅ : q₅ ∈ I.ofTerm Γ₅ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ I₄
  have ha₆ : d₆ ≫ d₅ ≫ d₄ ≫ a₃ ∈ I.ofTerm Γ₆ 0 (.bvar 4) := mem_ofTerm_bvar_succ I _ J₅ ha₅
  have hb₆ : d₆ ≫ d₅ ≫ d₄ ≫ b₃ ∈ I.ofTerm Γ₆ 0 (.bvar 3) := mem_ofTerm_bvar_succ I _ J₅ hb₅
  have hp₆ : d₆ ≫ p₅ ∈ I.ofTerm Γ₆ 0 (.bvar 2) := mem_ofTerm_bvar_succ I _ J₅ hp₅
  have hq₆ : d₆ ≫ q₅ ∈ I.ofTerm Γ₆ 0 (.bvar 1) := mem_ofTerm_bvar_succ I _ J₅ hq₅
  have hr₆ : r₆ ∈ I.ofTerm Γ₆ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ J₅
  have ha₇ : d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ a₃ ∈ I.ofTerm Γ₇ 0 (.bvar 5) := mem_ofTerm_bvar_succ I _ J₆ ha₆
  have hb₇ : d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ b₃ ∈ I.ofTerm Γ₇ 0 (.bvar 4) := mem_ofTerm_bvar_succ I _ J₆ hb₆
  have hp₇ : d₇ ≫ d₆ ≫ p₅ ∈ I.ofTerm Γ₇ 0 (.bvar 3) := mem_ofTerm_bvar_succ I _ J₆ hp₆
  have hq₇ : d₇ ≫ d₆ ≫ q₅ ∈ I.ofTerm Γ₇ 0 (.bvar 2) := mem_ofTerm_bvar_succ I _ J₆ hq₆
  have hr₇ : r₇ ∈ I.ofTerm Γ₇ 0 (.bvar 1) := mem_ofTerm_bvar_succ I _ J₆ hr₆
  have hs₇ : s₇ ∈ I.ofTerm Γ₇ 0 (.bvar 0) := mem_ofTerm_bvar_zero I _ J₆
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hA₁ : A₁ ∈ I.ofType Γ₁ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₁, hv₁, vA₁_tp, rfl⟩
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) := mem_ofType_el_bvar I hv₂
  have hA₃ : A₃ ∈ I.ofType Γ₃ 0 (.el (.bvar 2)) := mem_ofType_el_bvar I hv₃
  have hI₃ : I₃ ∈ I.ofType Γ₃ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨A₃, hA₃, a₃, ha₃, b₃, hb₃, a₃_tp, b₃_tp, rfl⟩
  have hA₄ : d₄ ≫ A₃ ∈ I.ofType Γ₄ 0 (.el (.bvar 3)) := mem_ofType_el_bvar I hv₄
  have hI₄ : I₄ ∈ I.ofType Γ₄ 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨d₄ ≫ A₃, hA₄, d₄ ≫ a₃, ha₄, d₄ ≫ b₃, hb₄,
      by rw [Category.assoc, a₃_tp], by rw [Category.assoc, b₃_tp],
      ((uHomSeq.idIntro 0).Id_comp d₄ a₃ b₃ a₃_tp b₃_tp).symm⟩
  have hA₅ : d₅ ≫ d₄ ≫ A₃ ∈ I.ofType Γ₅ 0 (.el (.bvar 4)) := mem_ofType_el_bvar I hv₅
  have hI₅ : I₅ ∈ I.ofType Γ₅ 0 (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 2)) :=
    I.mem_ofType_Id.2 ⟨d₅ ≫ d₄ ≫ A₃, hA₅, d₅ ≫ d₄ ≫ a₃, ha₅, d₅ ≫ d₄ ≫ b₃, hb₅,
      by rw [Category.assoc, Category.assoc, a₃_tp], by rw [Category.assoc, Category.assoc, b₃_tp], by
        dsimp only [I₅, I₄]
        rw [← Category.assoc d₅ d₄ I₃, ← (uHomSeq.idIntro 0).Id_comp (d₅ ≫ d₄) a₃ b₃ a₃_tp b₃_tp]
        simp only [Category.assoc]⟩
  have hJ₅ : J₅ ∈ I.ofType Γ₅ 0 (.Id (.Id (.el (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨I₅, hI₅, p₅, hp₅, q₅, hq₅, p₅_tp, q₅_tp, rfl⟩
  have hA₆ : d₆ ≫ d₅ ≫ d₄ ≫ A₃ ∈ I.ofType Γ₆ 0 (.el (.bvar 5)) := mem_ofType_el_bvar I hv₆
  have hI₆ : d₆ ≫ I₅ ∈ I.ofType Γ₆ 0 (.Id (.el (.bvar 5)) (.bvar 4) (.bvar 3)) :=
    I.mem_ofType_Id.2 ⟨d₆ ≫ d₅ ≫ d₄ ≫ A₃, hA₆, d₆ ≫ d₅ ≫ d₄ ≫ a₃, ha₆, d₆ ≫ d₅ ≫ d₄ ≫ b₃, hb₆,
      by rw [Category.assoc, Category.assoc, Category.assoc, a₃_tp],
      by rw [Category.assoc, Category.assoc, Category.assoc, b₃_tp], by
        dsimp only [I₅, I₄]
        rw [← Category.assoc d₆ d₅, ← Category.assoc (d₆ ≫ d₅) d₄ I₃,
          ← (uHomSeq.idIntro 0).Id_comp ((d₆ ≫ d₅) ≫ d₄) a₃ b₃ a₃_tp b₃_tp]
        simp only [Category.assoc]⟩
  have hJ₆ : J₆ ∈ I.ofType Γ₆ 0 (.Id (.Id (.el (.bvar 5)) (.bvar 4) (.bvar 3)) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨d₆ ≫ I₅, hI₆, d₆ ≫ p₅, hp₆, d₆ ≫ q₅, hq₆,
      by rw [Category.assoc, p₅_tp], by rw [Category.assoc, q₅_tp],
      ((uHomSeq.idIntro 0).Id_comp d₆ p₅ q₅ p₅_tp q₅_tp).symm⟩
  have hA₇ : d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ A₃ ∈ I.ofType Γ₇ 0 (.el (.bvar 6)) := mem_ofType_el_bvar I hv₇
  have hI₇ : d₇ ≫ d₆ ≫ I₅ ∈ I.ofType Γ₇ 0 (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) :=
    I.mem_ofType_Id.2 ⟨d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ A₃, hA₇, d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ a₃, ha₇, d₇ ≫ d₆ ≫ d₅ ≫ d₄ ≫ b₃, hb₇,
      by rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, a₃_tp],
      by rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, b₃_tp], by
        dsimp only [I₅, I₄]
        rw [← Category.assoc d₇ d₆, ← Category.assoc (d₇ ≫ d₆) d₅, ← Category.assoc ((d₇ ≫ d₆) ≫ d₅) d₄ I₃,
          ← (uHomSeq.idIntro 0).Id_comp (((d₇ ≫ d₆) ≫ d₅) ≫ d₄) a₃ b₃ a₃_tp b₃_tp]
        simp only [Category.assoc]⟩
  have hJ₇ : J₇ ∈ I.ofType Γ₇ 0 (.Id (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)) :=
    I.mem_ofType_Id.2 ⟨d₇ ≫ d₆ ≫ I₅, hI₇, d₇ ≫ d₆ ≫ p₅, hp₇, d₇ ≫ d₆ ≫ q₅, hq₇,
      by rw [Category.assoc, Category.assoc, p₅_tp], by rw [Category.assoc, Category.assoc, q₅_tp], by
        dsimp only [J₇, J₆]
        rw [← Category.assoc d₇ d₆ J₅, ← (uHomSeq.idIntro 0).Id_comp (d₇ ≫ d₆) p₅ q₅ p₅_tp q₅_tp]
        simp only [Category.assoc]⟩
  have hK₇ : K₇ ∈ I.ofType Γ₇ 0 (.Id (.Id (.Id (.el (.bvar 6)) (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨J₇, hJ₇, r₇, hr₇, s₇, hs₇, r₇_tp, s₇_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, T₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₁, hA₁, T₂, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, T₃, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, I₃, hI₃, T₄, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, I₄, hI₄, T₅, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, J₅, hJ₅, T₆, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, J₆, hJ₆, K₇, hK₇, rfl⟩

end IsGrpdAll

end GroupoidModel

end
