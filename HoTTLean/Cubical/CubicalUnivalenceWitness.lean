module

public import HoTTLean.Cubical.CubicalUnivalence

/-!
# Closed Semantic Witness & Syntactic Bridge for Untruncated Cubical Univalence (`ua₀`)

Constructs:
1. `contrStructOfSemanticIsContr_pull`: pullback naturality of `contrStructOfSemanticIsContr`.
2. `fibUAtPiEval` / `fibUAtSigPiEval` / `fibUAtSigPiContr`: O(1) abstract projections avoiding
   unfolding of nested `fibUAt` type formers.
3. `contrFiberDataOfSemanticEquiv` & `cubicalEquivOfSemanticEquiv`: converts any semantic
   element of `fibUAtEquiv A B` into a `CubicalEquiv A_I B_I`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. Pullback Naturality of `contrStructOfSemanticIsContr` & O(1) Projections -/

theorem fibUAtSig_fst_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {K I : CubeCat} (f : K ⟶ I) (γ : Γ.obj (op I))
    (p : ((fibUAtSig P).app (op I) γ).down.fam.fiber (𝟙 I))
    (p' : ((fibUAtSig P).app (op K) (Γ.map f.op γ)).down.fam.fiber (𝟙 K))
    (hp : HEq p' (((fibUAtSig P).app (op I) γ).down.fam.restr f (𝟙 I) p)) :
    HEq p'.1 ((A.app (op I) γ).down.fam.restr f (𝟙 I) p.1) := by
  have hA : (A.app (op K) (Γ.map f.op γ)).down = (A.app (op I) γ).down.pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f.op) γ)
  have hD : HEq (fibUAtDepFibFam P K (Γ.map f.op γ)) ((fibUAtDepFibFam P I γ).pull f) :=
    fibUAtDepFibFam_pull P f γ
  have hfst : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
      (D₁ : DepFibFam.{0} A₁) (D₂ : DepFibFam.{0} A₂) (_ : HEq D₁ D₂)
      (q₁ : (fibSigmaFam A₁ D₁).fam.fiber (𝟙 K)) (q₂ : (fibSigmaFam A₂ D₂).fam.fiber (𝟙 K)),
      HEq q₁ q₂ → HEq q₁.1 q₂.1 := by
    rintro _ _ rfl _ _ hD' _ _ hq; cases eq_of_heq hD'; cases eq_of_heq hq; rfl
  exact hfst _ _ hA _ _ hD p' _ hp

theorem fibUAtSig_sndAt_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {K I : CubeCat} (f : K ⟶ I) (γ : Γ.obj (op I))
    (p : ((fibUAtSig P).app (op I) γ).down.fam.fiber (𝟙 I))
    (p' : ((fibUAtSig P).app (op K) (Γ.map f.op γ)).down.fam.fiber (𝟙 K))
    (hp : HEq p' (((fibUAtSig P).app (op I) γ).down.fam.restr f (𝟙 I) p)) :
    HEq (fibUAtSigSndAt P (Γ.map f.op γ) p')
        ((P.app (op I) ⟨γ, p.1⟩).down.fam.restr f (𝟙 I) (fibUAtSigSndAt P γ p)) := by
  have hA : (A.app (op K) (Γ.map f.op γ)).down = (A.app (op I) γ).down.pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality f.op) γ)
  have hD : HEq (fibUAtDepFibFam P K (Γ.map f.op γ)) ((fibUAtDepFibFam P I γ).pull f) :=
    fibUAtDepFibFam_pull P f γ
  have hsnd : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
      (D₁ : DepFibFam.{0} A₁) (D₂ : DepFibFam.{0} A₂) (_ : HEq D₁ D₂)
      (q₁ : (fibSigmaFam A₁ D₁).fam.fiber (𝟙 K)) (q₂ : (fibSigmaFam A₂ D₂).fam.fiber (𝟙 K)),
      HEq q₁ q₂ → HEq q₁.2 q₂.2 := by
    rintro _ _ rfl _ _ hD' _ _ hq; cases eq_of_heq hD'; cases eq_of_heq hq; rfl
  have h2 := hsnd _ _ hA _ _ hD p' _ hp
  dsimp only [fibUAtSigSndAt]
  refine (cast_heq _ _).trans (h2.trans ?_)
  dsimp only [fibUAtDepFibFam, DepFibFam.pull, DepHSFam.pull, fibUAtDepHSFam]
  refine (cast_heq _ _).trans ?_
  have hcast : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A).obj (op I)) (_ : q₁ = q₂)
      (z : (P.app (op I) q₁).down.fam.fiber (𝟙 I)),
      HEq ((P.app (op I) q₁).down.fam.restr f (𝟙 I) z)
          ((P.app (op I) q₂).down.fam.restr f (𝟙 I)
            (cast (congrArg (fun q => (P.app (op I) q).down.fam.fiber (𝟙 I)) ‹q₁ = q₂›) z)) := by
    rintro _ _ rfl _; rfl
  exact hcast _ _ (fibUAtExtPt_id (A := A) γ p.1) p.2

private theorem pshPiFam_restr_app_heq {I K J : CubeCat} {A : HSFam.{0} I} {D : DepHSFam.{0} A}
    (f : K ⟶ I) (g : J ⟶ K) (q : (pshPiFam A D).fiber (𝟙 I)) (x : A.fiber (g ≫ f)) :
    HEq (((pshPiFam A D).restr f (𝟙 I) q).1 g x) (q.1 (g ≫ f) x) := by
  dsimp only [pshPiFam]
  exact cast_heq _ _

/-- Pullback naturality of `contrStructOfSemanticIsContr`. -/
theorem contrStructOfSemanticIsContr_pull {Γ : cSet.{4}} (X : Γ ⟶ fibUAt.{0, 4}.Ty)
    {K I : CubeCat} (f : K ⟶ I) (γ : Γ.obj (op I))
    (ic : ((fibUAtIsContr X).app (op I) γ).down.fam.fiber (𝟙 I))
    (ic' : ((fibUAtIsContr X).app (op K) (Γ.map f.op γ)).down.fam.fiber (𝟙 K))
    (hic : HEq ic' (((fibUAtIsContr X).app (op I) γ).down.fam.restr f (𝟙 I) ic)) :
    HEq (contrStructOfSemanticIsContr X (Γ.map f.op γ) ic')
        ((contrStructOfSemanticIsContr X γ ic).pull f) := by
  have hX : (X.app (op K) (Γ.map f.op γ)).down = (X.app (op I) γ).down.pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality f.op) γ)
  have hfst := fibUAtSig_fst_heq _ f γ ic ic' hic
  have hsnd := fibUAtSig_sndAt_heq _ f γ ic ic' hic
  have hmk : ∀ (F₁ F₂ : FibFam.{0} K) (_ : F₁ = F₂) (c₁ : ContrStruct F₁) (c₂ : ContrStruct F₂),
      HEq c₁.center c₂.center →
      (∀ {J : CubeCat} (g : J ⟶ K) (x₁ : F₁.fam.fiber g) (x₂ : F₂.fam.fiber g),
        HEq x₁ x₂ → HEq (c₁.contr g x₁) (c₂.contr g x₂)) →
      HEq c₁ c₂ := by
    rintro _ _ rfl c₁ c₂ hcen hcon
    have h1 : c₁.center = c₂.center := eq_of_heq hcen
    have h2 : @ContrStruct.contr _ _ c₁ = @ContrStruct.contr _ _ c₂ := by
      funext J g x; exact eq_of_heq (hcon g x x HEq.rfl)
    cases c₁; cases c₂; simp only at h1 h2; subst h1; subst h2; rfl
  refine hmk _ _ hX _ _ hfst fun {J} g x₁ x₂ hx => ?_
  dsimp only [contrStructOfSemanticIsContr, ContrStruct.pull]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hpt : (fibUAt.{0, 4}.ext X).map f.op ⟨γ, ic.1⟩ = ⟨Γ.map f.op γ, ic'.1⟩ :=
    Sigma.ext rfl ((cast_heq _ _).trans hfst.symm)
  let X_c := fibUAt.{0, 4}.disp X ≫ X
  have hc_tp : (fibUAt.{0, 4}.disp X_c ≫ fibUAt.{0, 4}.var X) ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp X_c ≫ X_c := by
    rw [Category.assoc, fibUAt.{0, 4}.var_tp, ← Category.assoc]
  let IdTy : fibUAt.{0, 4}.ext X_c ⟶ fibUAt.{0, 4}.Ty :=
    fibUAtId (fibUAt.{0, 4}.disp X_c ≫ fibUAt.{0, 4}.var X) (fibUAt.{0, 4}.var X_c) hc_tp (fibUAt.{0, 4}.var_tp X_c)
  have hD : HEq (fibUAtDepFibFam.{0, 4} IdTy K ⟨Γ.map f.op γ, ic'.1⟩)
      ((fibUAtDepFibFam.{0, 4} IdTy I ⟨γ, ic.1⟩).pull f) := by
    rw [← hpt]; exact fibUAtDepFibFam_pull IdTy f ⟨γ, ic.1⟩
  have hpi_ev : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
      (D₁ : DepFibFam.{0} A₁) (D₂ : DepFibFam.{0} A₂) (_ : HEq D₁ D₂)
      (q₁ : (fibPiFam A₁ D₁).fam.fiber (𝟙 K)) (q₂ : (fibPiFam A₂ D₂).fam.fiber (𝟙 K)),
      HEq q₁ q₂ →
      ∀ (a₁ : A₁.fam.fiber g) (a₂ : A₂.fam.fiber g), HEq a₁ a₂ →
        HEq (q₁.1 g a₁) (q₂.1 g a₂) := by
    rintro _ _ rfl _ _ hD' _ _ hq _ _ ha
    cases eq_of_heq hD'; cases eq_of_heq hq; cases eq_of_heq ha; rfl
  have hev : HEq ((fibUAtSigSndAt _ (Γ.map f.op γ) ic').1 g x₁)
      ((fibUAtSigSndAt _ γ ic).1 (g ≫ f) x₂) :=
    (hpi_ev _ _ hX _ _ hD _ _ hsnd x₁ x₂ hx).trans (pshPiFam_restr_app_heq f g (fibUAtSigSndAt _ γ ic) x₂)
  have hsw_val : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂)
      (a₀ a₁ : Y₁.fam.fiber (𝟙 J)) (b₀ b₁ : Y₂.fam.fiber (𝟙 J))
      (_ : HEq a₀ b₀) (_ : HEq a₁ b₁)
      (s₁ : SwanIdElem Y₁.fam a₀ a₁ (𝟙 J)) (s₂ : SwanIdElem Y₂.fam b₀ b₁ (𝟙 J)),
      HEq s₁ s₂ → HEq (swanToPath s₁).1 (swanToPath s₂).1 := by
    rintro _ _ rfl _ _ _ _ h0 h1 _ _ hs
    cases eq_of_heq h0; cases eq_of_heq h1; cases eq_of_heq hs; rfl
  have hYJ : (X.app (op J) (Γ.map g.op (Γ.map f.op γ))).down =
      (X.app (op J) (Γ.map (g ≫ f).op γ)).down := by
    congr 1; congr 1; exact (ConcreteCategory.congr_hom (Γ.map_comp f.op g.op) γ).symm
  have hc_heq : HEq
      ((X.app (op K) (Γ.map f.op γ)).down.fam.restr g (𝟙 K) ic'.1)
      ((X.app (op I) γ).down.fam.restr (g ≫ f) (𝟙 I) ic.1) := by
    have haux : ∀ (Y₁ Y₂ : FibFam.{0} K) (_ : Y₁ = Y₂) (z₁ : Y₁.fam.fiber (𝟙 K)) (z₂ : Y₂.fam.fiber (𝟙 K)),
        HEq z₁ z₂ → HEq (Y₁.fam.restr g (𝟙 K) z₁) (Y₂.fam.restr g (𝟙 K) z₂) := by
      rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact (haux _ _ hX _ _ hfst).trans (heq_of_eq ((X.app (op I) γ).down.fam.restr_comp g f (𝟙 I) ic.1).symm)
  exact hsw_val _ _ hYJ _ _ _ _
    ((cast_heq _ _).trans ((cast_heq _ _).trans (hc_heq.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
    ((cast_heq _ _).trans ((cast_heq _ _).trans (hx.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))))
    _ _ hev

/-- Generic O(1) evaluation of a `fibUAtPi P` section. -/
def fibUAtPiEval {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (q : ((fibUAtPi P).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (a : (A.app (op I) γ).down.fam.fiber g) :
    (P.app (op J) (fibUAtExtPt γ g a)).down.fam.fiber (𝟙 J) :=
  q.1 g a

/-- Generic O(1) naturality of `fibUAtPiEval`. -/
theorem fibUAtPiEval_nat {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (q : ((fibUAtPi P).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (a : (A.app (op I) γ).down.fam.fiber g) :
    HEq ((P.app (op J) (fibUAtExtPt γ g a)).down.fam.restr h (𝟙 J) (fibUAtPiEval P γ q g a))
        (fibUAtPiEval P γ q (h ≫ g) ((A.app (op I) γ).down.fam.restr h g a)) := by
  have hnat := q.2 h g a
  dsimp only [fibUAtDepHSFam] at hnat
  exact (cast_heq _ _).symm.trans hnat

/-- Generic O(1) evaluation of a `fibUAtSig (fibUAtPi P)` element. -/
def fibUAtSigPiEval {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (p : ((fibUAtSig (fibUAtPi P)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) ⟨γ, p.1⟩).down.fam.fiber g) :
    (P.app (op J) (fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) g b)).down.fam.fiber (𝟙 J) :=
  (fibUAtSigSndAt (fibUAtPi P) γ p).1 g b

/-- Generic O(1) naturality of `fibUAtSigPiEval`. -/
theorem fibUAtSigPiEval_nat {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (p : ((fibUAtSig (fibUAtPi P)).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (b : (B.app (op I) ⟨γ, p.1⟩).down.fam.fiber g) :
    HEq ((P.app (op J) (fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) g b)).down.fam.restr h (𝟙 J)
          (fibUAtSigPiEval P γ p g b))
        (fibUAtSigPiEval P γ p (h ≫ g) ((B.app (op I) ⟨γ, p.1⟩).down.fam.restr h g b)) :=
  fibUAtPiEval_nat P (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) (fibUAtSigSndAt (fibUAtPi P) γ p) h g b

/-- Generic O(1) `ContrStruct` extraction from `fibUAtSig (fibUAtPi (fibUAtIsContr F))`. -/
def fibUAtSigPiContr {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (F : fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (p : ((fibUAtSig (fibUAtPi (fibUAtIsContr F))).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) ⟨γ, p.1⟩).down.fam.fiber g) :
    ContrStruct (F.app (op J) (fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) g b)).down :=
  contrStructOfSemanticIsContr F _ (fibUAtSigPiEval (fibUAtIsContr F) γ p g b)

/-- Generic O(1) naturality of `fibUAtSigPiContr`. -/
theorem fibUAtSigPiContr_nat {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (F : fibUAt.{0, 4}.ext B ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (p : ((fibUAtSig (fibUAtPi (fibUAtIsContr F))).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (b : (B.app (op I) ⟨γ, p.1⟩).down.fam.fiber g) :
    HEq (fibUAtSigPiContr F γ p (h ≫ g) ((B.app (op I) ⟨γ, p.1⟩).down.fam.restr h g b))
        ((fibUAtSigPiContr F γ p g b).pull h) := by
  have hpt : (fibUAt.{0, 4}.ext B).map h.op
      (fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) g b) =
      fibUAtExtPt (A := B) (⟨γ, p.1⟩ : (fibUAt.{0, 4}.ext A).obj (op I)) (h ≫ g)
        ((B.app (op I) ⟨γ, p.1⟩).down.fam.restr h g b) := by
    refine Sigma.ext (ConcreteCategory.congr_hom ((fibUAt.{0, 4}.ext A).map_comp g.op h.op) ⟨γ, p.1⟩).symm ?_
    have hBJ : (B.app (op J) ((fibUAt.{0, 4}.ext A).map g.op ⟨γ, p.1⟩)).down = (B.app (op I) ⟨γ, p.1⟩).down.pull g :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) ⟨γ, p.1⟩)
    have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (𝟙 J)),
        HEq (Y₁.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›.symm) z))
            (Y₂.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
    exact (cast_heq _ _).trans ((hcast _ _ hBJ b).trans (cast_heq _ _).symm)
  have hcast : ∀ (p₁ p₂ : (fibUAt.{0, 4}.ext B).obj (op K)) (_ : p₁ = p₂)
      (z₁ : ((fibUAtIsContr F).app (op K) p₁).down.fam.fiber (𝟙 K))
      (z₂ : ((fibUAtIsContr F).app (op K) p₂).down.fam.fiber (𝟙 K)),
      HEq z₁ z₂ → HEq (contrStructOfSemanticIsContr F p₁ z₁) (contrStructOfSemanticIsContr F p₂ z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  refine (hcast _ _ hpt.symm _
    (cast (congrArg (fun q => ((fibUAtIsContr F).app (op K) q).down.fam.fiber (𝟙 K)) hpt.symm)
      (fibUAtSigPiEval (fibUAtIsContr F) γ p (h ≫ g) ((B.app (op I) ⟨γ, p.1⟩).down.fam.restr h g b)))
    (cast_heq _ _).symm).trans ?_
  refine contrStructOfSemanticIsContr_pull F h _ _ _ ?_
  exact (cast_heq _ _).trans (fibUAtSigPiEval_nat (fibUAtIsContr F) γ p h g b).symm

/-! ## 2. Modular `ContrFiberData` & `CubicalEquiv` Extraction from `fibUAtEquiv A B` -/

/-- Context point in `ext (disp (A → B) ≫ B)` associated to `(γ, f, g, b)`. -/
def equivPt {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g) :
    (fibUAt.{0, 4}.ext (fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B)).obj (op J) :=
  fibUAtExtPt (A := fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B)
    (⟨γ, f⟩ : (fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B))).obj (op I)) g b

private theorem equivPt_nat {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g) :
    (fibUAt.{0, 4}.ext (fibUAt.{0, 4}.disp (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ≫ B)).map h.op (equivPt A B γ f g b) =
      equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) := by
  refine Sigma.ext (ConcreteCategory.congr_hom ((fibUAt.{0, 4}.ext _).map_comp g.op h.op) ⟨γ, f⟩).symm ?_
  have hBJ : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (𝟙 J)),
      HEq (Y₁.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›.symm) z))
          (Y₂.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
  exact (cast_heq _ _).trans ((hcast _ _ hBJ b).trans (cast_heq _ _).symm)

private theorem fibUAtUnLam_eval_heq {Δ : cSet.{4}}
    (A' B' : Δ ⟶ fibUAt.{0, 4}.Ty)
    (f' : Δ ⟶ fibUAt.{0, 4}.Tm)
    (hf' : f' ≫ fibUAt.{0, 4}.tp = fibUAtPi (fibUAt.{0, 4}.disp A' ≫ B'))
    {J : CubeCat} (δ : Δ.obj (op J)) (a' : (A'.app (op J) δ).down.fam.fiber (𝟙 J))
    {X₂ : HSFam.{0} J} (hX : (A'.app (op J) δ).down.fam = X₂)
    {D₂ : DepHSFam.{0} X₂} (hD : HEq (fibUAtDepHSFam (fibUAt.{0, 4}.disp A' ≫ B') J δ) D₂)
    (q₂ : (pshPiFam X₂ D₂).fiber (𝟙 J)) (hq : HEq (f'.app (op J) δ).down.2 q₂)
    (u₂ : X₂.fiber (𝟙 J)) (hu : HEq a' u₂) :
    HEq ((fibUAtUnLam (fibUAt.{0, 4}.disp A' ≫ B') f' hf').app (op J) ⟨δ, a'⟩).down.2 (q₂.1 (𝟙 J) u₂) := by
  dsimp only [fibUAtUnLam]
  refine (cast_heq _ _).trans ?_
  have hfn : ∀ (X₁ X₂ : HSFam.{0} J) (_ : X₁ = X₂)
      (D₁ : DepHSFam.{0} X₁) (D₂ : DepHSFam.{0} X₂) (_ : HEq D₁ D₂)
      (q₁ : (pshPiFam X₁ D₁).fiber (𝟙 J)) (q₂ : (pshPiFam X₂ D₂).fiber (𝟙 J)),
      HEq q₁ q₂ → ∀ (u₁ : X₁.fiber (𝟙 J)) (u₂ : X₂.fiber (𝟙 J)), HEq u₁ u₂ →
        HEq (q₁.1 (𝟙 J) u₁) (q₂.1 (𝟙 J) u₂) := by
    rintro _ _ rfl _ _ hD' _ _ hq' _ _ hu'; cases eq_of_heq hD'; cases eq_of_heq hq'; cases eq_of_heq hu'; rfl
  exact hfn (A'.app (op J) δ).down.fam X₂ hX
    (fibUAtDepHSFam (fibUAt.{0, 4}.disp A' ≫ B') J δ) D₂ hD _ q₂ ((cast_heq _ _).trans hq) a' u₂ hu

private theorem depHSFam_heq {I : CubeCat} {A₁ A₂ : HSFam.{0} I} (hA : A₁ = A₂)
    {D₁ : DepHSFam.{0} A₁} {D₂ : DepHSFam.{0} A₂}
    (hf : ∀ {J : CubeCat} (g : J ⟶ I) (a₁ : A₁.fiber g) (a₂ : A₂.fiber g), HEq a₁ a₂ → D₁.fiber g a₁ = D₂.fiber g a₂)
    (hr : ∀ {K J : CubeCat} (r : K ⟶ J) (g : J ⟶ I) (a₁ : A₁.fiber g) (a₂ : A₂.fiber g), HEq a₁ a₂ →
      ∀ (y₁ : D₁.fiber g a₁) (y₂ : D₂.fiber g a₂), HEq y₁ y₂ → HEq (D₁.restr r g y₁) (D₂.restr r g y₂)) :
    HEq D₁ D₂ := by
  subst hA
  exact heq_of_eq (depHSFam_ext (fun g a => hf g a a HEq.rfl) (fun {_ _} r g {a} y₁ y₂ hy => hr r g a a HEq.rfl y₁ y₂ hy))

private theorem equivFa_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (a : (A.app (op I) γ).down.fam.fiber g) :
    let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
    let dF := fibUAt.{0, 4}.disp Arr
    let dB := fibUAt.{0, 4}.disp (dF ≫ B)
    let A_fb := dB ≫ dF ≫ A
    let B_fb := dB ≫ dF ≫ B
    let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
    have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
    have hA : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
    let a' : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J) :=
      cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA.symm) a
    HEq ((fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp).app (op J) ⟨equivPt A B γ f g b, a'⟩).down.2
        (fibUAtPiEval (fibUAt.{0, 4}.disp A ≫ B) γ f g a) := by
  intro Arr dF dB A_fb B_fb f_fb hfb_tp hA a'
  have hD : HEq (fibUAtDepHSFam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) J (equivPt A B γ f g b))
      ((fibUAtDepHSFam (fibUAt.{0, 4}.disp A ≫ B) I γ).pull g) := by
    have hD1 : HEq (fibUAtDepHSFam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) J (equivPt A B γ f g b))
        (fibUAtDepHSFam (fibUAt.{0, 4}.disp A ≫ B) J (Γ.map g.op γ)) :=
      depHSFam_heq rfl (fun _ _ _ _ => rfl) (fun {_ _} _ _ _ _ _ _ _ hy => by cases eq_of_heq hy; rfl)
    have hD2 : HEq (fibUAtDepHSFam (fibUAt.{0, 4}.disp A ≫ B) J (Γ.map g.op γ))
        ((fibUAtDepHSFam (fibUAt.{0, 4}.disp A ≫ B) I γ).pull g) :=
      depHSFam_heq (congrArg FibFam.fam hA)
        (fun τ _ _ _ => congrArg (fun Y : FibFam.{0} _ => Y.fam.fiber (𝟙 _))
          (congrArg (fun x => (B.app (op _) x).down) (ConcreteCategory.congr_hom (Γ.map_comp g.op τ.op) γ).symm :
            (B.app (op _) (Γ.map τ.op (Γ.map g.op γ))).down = (B.app (op _) (Γ.map (τ ≫ g).op γ)).down))
        (fun {_ _} r τ _ _ _ y₁ y₂ hy => by
          dsimp only [fibUAtDepHSFam, DepHSFam.pull]
          refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          have hmc : Γ.map τ.op (Γ.map g.op γ) = Γ.map (τ ≫ g).op γ :=
            (ConcreteCategory.congr_hom (Γ.map_comp g.op τ.op) γ).symm
          have haux : ∀ (γ₁ γ₂ : Γ.obj (op _)) (_ : γ₁ = γ₂)
              (z₁ : (B.app (op _) γ₁).down.fam.fiber (𝟙 _)) (z₂ : (B.app (op _) γ₂).down.fam.fiber (𝟙 _)),
              HEq z₁ z₂ → HEq ((B.app (op _) γ₁).down.fam.restr r (𝟙 _) z₁) ((B.app (op _) γ₂).down.fam.restr r (𝟙 _) z₂) := by
            rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
          exact haux _ _ hmc y₁ y₂ hy)
    exact hD1.trans hD2
  refine (fibUAtUnLam_eval_heq A_fb B_fb f_fb hfb_tp (equivPt A B γ f g b) a'
    (congrArg FibFam.fam hA) hD
    (((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.restr g (𝟙 I) f)
    (cast_heq _ _)
    a (cast_heq _ _)).trans ?_
  exact pshPiFam_restr_app_heq g (𝟙 J) f a

/-- Construct an element of `fibUAtSig P` at `𝟙 I` from `(a, p)` without unfolding `P`. -/
def fibUAtSigMk {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty) {I : CubeCat} (γ : Γ.obj (op I))
    (a : (A.app (op I) γ).down.fam.fiber (𝟙 I))
    (p : (P.app (op I) ⟨γ, a⟩).down.fam.fiber (𝟙 I)) :
    ((fibUAtSig P).app (op I) γ).down.fam.fiber (𝟙 I) :=
  ⟨a, cast (congrArg (fun q => (P.app (op I) q).down.fam.fiber (𝟙 I))
    (fibUAtExtPt_id γ a)).symm p⟩

private theorem fibUAtSigSndAt_mk {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty) {I : CubeCat} (γ : Γ.obj (op I))
    (a : (A.app (op I) γ).down.fam.fiber (𝟙 I))
    (p : (P.app (op I) ⟨γ, a⟩).down.fam.fiber (𝟙 I)) :
    fibUAtSigSndAt P γ (fibUAtSigMk P γ a p) = p := by
  dsimp only [fibUAtSigSndAt, fibUAtSigMk]
  rw [cast_cast, cast_eq]

private theorem fibUAtSigMk_restr_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty) {I J : CubeCat}
    (h : J ⟶ I) (γ : Γ.obj (op I))
    (a : (A.app (op I) γ).down.fam.fiber (𝟙 I))
    (p : (P.app (op I) ⟨γ, a⟩).down.fam.fiber (𝟙 I))
    (a' : (A.app (op J) (Γ.map h.op γ)).down.fam.fiber (𝟙 J))
    (p' : (P.app (op J) ⟨Γ.map h.op γ, a'⟩).down.fam.fiber (𝟙 J))
    (ha : HEq ((A.app (op I) γ).down.fam.restr h (𝟙 I) a) a')
    (hp : HEq ((P.app (op I) ⟨γ, a⟩).down.fam.restr h (𝟙 I) p) p') :
    HEq (((fibUAtSig P).app (op I) γ).down.fam.restr h (𝟙 I) (fibUAtSigMk P γ a p))
        (fibUAtSigMk P (Γ.map h.op γ) a' p') := by
  have hA' : (A.app (op J) (Γ.map h.op γ)).down = (A.app (op I) γ).down.pull h :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality h.op) γ)
  have hA : (A.app (op I) γ).down.fam.pull h = (A.app (op J) (Γ.map h.op γ)).down.fam :=
    (congrArg FibFam.fam hA').symm
  have hDfam : ∀ {X₁ X₂ : FibFam.{0} J} (_ : X₁ = X₂) (D₁ : DepFibFam.{0} X₁) (D₂ : DepFibFam.{0} X₂),
      HEq D₁ D₂ → HEq D₁.fam D₂.fam := by rintro _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
  have hD : HEq ((fibUAtDepHSFam P I γ).pull h) (fibUAtDepHSFam P J (Γ.map h.op γ)) :=
    hDfam hA'.symm _ _ (fibUAtDepFibFam_pull P h γ).symm
  have hsig_ext : ∀ (A₁ A₂ : HSFam.{0} J) (_ : A₁ = A₂)
      (D₁ : DepHSFam.{0} A₁) (D₂ : DepHSFam.{0} A₂) (_ : HEq D₁ D₂)
      (u₁ : (pshSigmaFam A₁ D₁).fiber (𝟙 J)) (u₂ : (pshSigmaFam A₂ D₂).fiber (𝟙 J)),
      HEq u₁.1 u₂.1 → HEq u₁.2 u₂.2 → HEq u₁ u₂ := by
    rintro _ _ rfl _ _ hD' _ _ h1 h2; cases eq_of_heq hD'; exact heq_of_eq (Sigma.ext (eq_of_heq h1) h2)
  refine hsig_ext _ _ hA _ _ hD _ _ ha ?_
  dsimp only [fibUAtSigMk, DepHSFam.pull, fibUAtDepHSFam]
  have hcast_restr : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A).obj (op I)) (_ : q₁ = q₂)
      (z : (P.app (op I) q₂).down.fam.fiber (𝟙 I)),
      HEq ((P.app (op I) q₁).down.fam.restr h (𝟙 I)
            (cast (congrArg (fun q => (P.app (op I) q).down.fam.fiber (𝟙 I)) ‹q₁ = q₂›.symm) z))
          ((P.app (op I) q₂).down.fam.restr h (𝟙 I) z) := by rintro _ _ rfl _; rfl
  exact (cast_heq _ _).trans ((hcast_restr _ _ (fibUAtExtPt_id γ a) p).trans (hp.trans (cast_heq _ _).symm))

def fibUAtIdMk {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I))
    (p : (A.app (op I) γ).down.fam.fiber (CubeCat.wk I ≫ 𝟙 I))
    (hp0 : HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₀.app (op I) γ).down.2)
    (hp1 : HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₁.app (op I) γ).down.2) :
    ((fibUAtId a₀ a₁ h₀ h₁).app (op I) γ).down.fam.fiber (𝟙 I) :=
  pathToSwan ⟨p, ⟨hp0.trans ((cast_heq _ _).symm.trans
      (heq_of_eq ((A.app (op I) γ).down.fam.restr_id (𝟙 I) _)).symm),
    hp1.trans ((cast_heq _ _).symm.trans
      (heq_of_eq ((A.app (op I) γ).down.fam.restr_id (𝟙 I) _)).symm)⟩⟩

def fibUAtIdVal {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I))
    (sw : ((fibUAtId a₀ a₁ h₀ h₁).app (op I) γ).down.fam.fiber (𝟙 I)) :
    (A.app (op I) γ).down.fam.fiber (CubeCat.wk I ≫ 𝟙 I) :=
  (swanToPath sw).1

private theorem fibUAtIdVal_path0 {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I))
    (sw : ((fibUAtId a₀ a₁ h₀ h₁).app (op I) γ).down.fam.fiber (𝟙 I)) :
    HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) (fibUAtIdVal a₀ a₁ h₀ h₁ γ sw))
        (a₀.app (op I) γ).down.2 :=
  (swanToPath sw).2.1.trans ((heq_of_eq ((A.app (op I) γ).down.fam.restr_id (𝟙 I) _)).trans (cast_heq _ _))

private theorem fibUAtIdVal_path1 {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I))
    (sw : ((fibUAtId a₀ a₁ h₀ h₁).app (op I) γ).down.fam.fiber (𝟙 I)) :
    HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) (fibUAtIdVal a₀ a₁ h₀ h₁ γ sw))
        (a₁.app (op I) γ).down.2 :=
  (swanToPath sw).2.2.trans ((heq_of_eq ((A.app (op I) γ).down.fam.restr_id (𝟙 I) _)).trans (cast_heq _ _))

private theorem fibUAtIdVal_mk {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I))
    (p : (A.app (op I) γ).down.fam.fiber (CubeCat.wk I ≫ 𝟙 I))
    (hp0 : HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₀.app (op I) γ).down.2)
    (hp1 : HEq ((A.app (op I) γ).down.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₁.app (op I) γ).down.2) :
    fibUAtIdVal a₀ a₁ h₀ h₁ γ (fibUAtIdMk a₀ a₁ h₀ h₁ γ p hp0 hp1) = p := rfl

private theorem fibUAtId_endpoint_nat {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a : Γ ⟶ fibUAt.{0, 4}.Tm) (ha : a ≫ fibUAt.{0, 4}.tp = A)
    {J K : CubeCat} (h : K ⟶ J) (γ : Γ.obj (op J)) :
    HEq ((A.app (op J) γ).down.fam.restr h (𝟙 J)
          (cast (congrArg (fun X : FibFam.{0} J => X.fam.fiber (𝟙 J))
            (congrArg (fun m : Γ ⟶ fibUAt.{0, 4}.Ty => (m.app (op J) γ).down) ha)) (a.app (op J) γ).down.2))
        (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K))
            (congrArg (fun m : Γ ⟶ fibUAt.{0, 4}.Ty => (m.app (op K) (Γ.map h.op γ)).down) ha))
          (a.app (op K) (Γ.map h.op γ)).down.2) := by
  have hnat : (a.app (op K) (Γ.map h.op γ)).down =
      ⟨(a.app (op J) γ).down.1.pull h, (a.app (op J) γ).down.1.fam.restr h (𝟙 J) (a.app (op J) γ).down.2⟩ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (a.naturality h.op) γ)
  have hnat2 : HEq ((a.app (op J) γ).down.1.fam.restr h (𝟙 J) (a.app (op J) γ).down.2)
      (a.app (op K) (Γ.map h.op γ)).down.2 := by
    have hsig : ∀ {α : Type 1} {P : α → Type 0} (u v : Σ x : α, P x), u = v → HEq u.2 v.2 := by
      rintro _ _ _ _ rfl; rfl
    exact (hsig _ _ hnat).symm
  have hEq : (a.app (op J) γ).down.1 = (A.app (op J) γ).down :=
    congrArg (fun m : Γ ⟶ fibUAt.{0, 4}.Ty => (m.app (op J) γ).down) ha
  have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (𝟙 J)),
      HEq (Y₂.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›) z))
          (Y₁.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
  exact (hcast _ _ hEq _).trans (hnat2.trans (cast_heq _ _).symm)

private theorem fibUAtIdMk_restr_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {J K : CubeCat} (h : K ⟶ J) (γ : Γ.obj (op J))
    (p : (A.app (op J) γ).down.fam.fiber (CubeCat.wk J ≫ 𝟙 J))
    (hp0 : HEq ((A.app (op J) γ).down.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J) p) (a₀.app (op J) γ).down.2)
    (hp1 : HEq ((A.app (op J) γ).down.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J) p) (a₁.app (op J) γ).down.2)
    (p' : (A.app (op K) (Γ.map h.op γ)).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K))
    (hp0' : HEq ((A.app (op K) (Γ.map h.op γ)).down.fam.restr (CubeCat.face0 K) (CubeCat.wk K ≫ 𝟙 K) p') (a₀.app (op K) (Γ.map h.op γ)).down.2)
    (hp1' : HEq ((A.app (op K) (Γ.map h.op γ)).down.fam.restr (CubeCat.face1 K) (CubeCat.wk K ≫ 𝟙 K) p') (a₁.app (op K) (Γ.map h.op γ)).down.2)
    (hp : HEq ((A.app (op J) γ).down.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J) p) p') :
    HEq (((fibUAtId a₀ a₁ h₀ h₁).app (op J) γ).down.fam.restr h (𝟙 J) (fibUAtIdMk a₀ a₁ h₀ h₁ γ p hp0 hp1))
        (fibUAtIdMk a₀ a₁ h₀ h₁ (Γ.map h.op γ) p' hp0' hp1') := by
  have hA' : (A.app (op K) (Γ.map h.op γ)).down = (A.app (op J) γ).down.pull h :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality h.op) γ)
  have hA_eq : (A.app (op J) γ).down.fam.pull h = (A.app (op K) (Γ.map h.op γ)).down.fam :=
    (congrArg FibFam.fam hA').symm
  have hsw_ext : ∀ (B₁ : HSFam.{0} J) (x₀ x₁ : B₁.fiber (𝟙 J))
      (B₂ : HSFam.{0} K) (_ : B₁.pull h = B₂)
      (y₀ y₁ : B₂.fiber (𝟙 K)) (_ : HEq (B₁.restr h (𝟙 J) x₀) y₀) (_ : HEq (B₁.restr h (𝟙 J) x₁) y₁)
      (s₁ : SwanIdElem B₁ x₀ x₁ h) (s₂ : SwanIdElem B₂ y₀ y₁ (𝟙 K)),
      HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
    rintro B₁ x₀ x₁ _ rfl _ _ hy₀ hy₁ s₁ s₂ hpp hc
    cases eq_of_heq hy₀; cases eq_of_heq hy₁
    rw [swanIdElem_pull_heq_iff h B₁ x₀ x₁ (𝟙 K) s₁ s₂]
    refine ⟨?_, hc⟩
    have hsub : ∀ {α₁ α₂ : Type 0} (_ : α₁ = α₂) {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
        (_ : HEq P₁ P₂) (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁.1 u₂.1 → HEq u₁ u₂ := by
      rintro _ _ rfl _ _ hP _ _ hu; cases eq_of_heq hP; exact heq_of_eq (Subtype.ext (eq_of_heq hu))
    exact hsub rfl (by
      have h0 : HEq (B₁.restr (h ≫ 𝟙 J) (𝟙 J) x₀) ((B₁.pull h).restr (𝟙 K) (𝟙 K) (B₁.restr h (𝟙 J) x₀)) :=
        (B₁.restr_heq_of_eq (Category.comp_id h) (𝟙 J) x₀).trans
          (heq_of_eq ((B₁.pull h).restr_id (𝟙 K) _)).symm
      have h1 : HEq (B₁.restr (h ≫ 𝟙 J) (𝟙 J) x₁) ((B₁.pull h).restr (𝟙 K) (𝟙 K) (B₁.restr h (𝟙 J) x₁)) :=
        (B₁.restr_heq_of_eq (Category.comp_id h) (𝟙 J) x₁).trans
          (heq_of_eq ((B₁.pull h).restr_id (𝟙 K) _)).symm
      exact heq_of_eq (funext fun x => propext ⟨fun ⟨hx0, hx1⟩ => ⟨hx0.trans h0, hx1.trans h1⟩,
        fun ⟨hx0, hx1⟩ => ⟨hx0.trans h0.symm, hx1.trans h1.symm⟩⟩)) _ _ hpp
  refine hsw_ext _ _ _ _ hA_eq _ _
    (fibUAtId_endpoint_nat a₀ h₀ h γ) (fibUAtId_endpoint_nat a₁ h₁ h γ) _ _ ?_ (by ext ρ; rfl)
  dsimp only [fibUAtIdMk, pshSwanIdFam, pshPathFam, pathToSwan]
  exact (cast_heq _ _).trans hp

private theorem fibUAtIdVal_restr_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : Γ ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = A) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = A)
    {J K : CubeCat} (h : K ⟶ J) (γ : Γ.obj (op J))
    (sw : ((fibUAtId a₀ a₁ h₀ h₁).app (op J) γ).down.fam.fiber (𝟙 J))
    (sw' : ((fibUAtId a₀ a₁ h₀ h₁).app (op K) (Γ.map h.op γ)).down.fam.fiber (𝟙 K))
    (hsw : HEq (((fibUAtId a₀ a₁ h₀ h₁).app (op J) γ).down.fam.restr h (𝟙 J) sw) sw') :
    HEq ((A.app (op J) γ).down.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J) (fibUAtIdVal a₀ a₁ h₀ h₁ γ sw))
        (fibUAtIdVal a₀ a₁ h₀ h₁ (Γ.map h.op γ) sw') := by
  have hA' : (A.app (op K) (Γ.map h.op γ)).down = (A.app (op J) γ).down.pull h :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality h.op) γ)
  have hA_eq : (A.app (op J) γ).down.fam.pull h = (A.app (op K) (Γ.map h.op γ)).down.fam :=
    (congrArg FibFam.fam hA').symm
  have hsp : ∀ (B₁ : HSFam.{0} J) (x₀ x₁ : B₁.fiber (𝟙 J))
      (B₂ : HSFam.{0} K) (_ : B₁.pull h = B₂)
      (y₀ y₁ : B₂.fiber (𝟙 K)) (_ : HEq (B₁.restr h (𝟙 J) x₀) y₀) (_ : HEq (B₁.restr h (𝟙 J) x₁) y₁)
      (s₁ : SwanIdElem B₁ x₀ x₁ h) (s₂ : SwanIdElem B₂ y₀ y₁ (𝟙 K)),
      HEq s₁ s₂ → HEq s₁.1.1 s₂.1.1 := by
    rintro B₁ x₀ x₁ _ rfl _ _ hy₀ hy₁ s₁ s₂ hs
    cases eq_of_heq hy₀; cases eq_of_heq hy₁
    exact ((swanIdElem_pull_heq_iff h B₁ x₀ x₁ (𝟙 K) s₁ s₂).mp hs).1
  exact pshPathFam_restr_val_heq h hA_eq
    (fibUAtId_endpoint_nat a₀ h₀ h γ) (fibUAtId_endpoint_nat a₁ h₁ h γ)
    (swanToPath sw) (swanToPath sw')
    (hsp _ _ _ _ hA_eq _ _ (fibUAtId_endpoint_nat a₀ h₀ h γ) (fibUAtId_endpoint_nat a₁ h₁ h γ) _ _ hsw)

def equivToFibSw {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    have hA : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
      congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
    let a' : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J) :=
      cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA.symm) fe.val
    ((fibUAtEquivFibIdTy A B).app (op J) ⟨equivPt A B γ f g b, a'⟩).down.fam.fiber (𝟙 J) :=
  have hA : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
  have hB : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  let a' : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J) :=
    cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA.symm) fe.val
  let p' : (B.app (op J) (Γ.map g.op γ)).down.fam.fiber (CubeCat.wk J ≫ 𝟙 J) :=
    cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) hB.symm) fe.path
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  let A_fb := dB ≫ dF ≫ A
  let B_fb := dB ≫ dF ≫ B
  let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
  have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
  let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  let b_a := fibUAt.{0, 4}.disp A_fb ≫ fibUAt.{0, 4}.var (dF ≫ B)
  have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    fibUAtUnLam_tp (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    (Category.assoc _ _ _).trans (congrArg (fibUAt.{0, 4}.disp A_fb ≫ ·) (fibUAt.{0, 4}.var_tp (dF ≫ B)))
  fibUAtIdMk fa b_a hfa hba ⟨equivPt A B γ f g b, a'⟩ p'
    (by
      have hcast0 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₁.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›.symm) z))
              (Y₂.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J) z) := by rintro _ _ rfl _; rfl
      refine (hcast0 _ _ hB fe.path).trans (fe.path0.trans ?_)
      dsimp only [famMapOfSemanticFn]
      exact (cast_heq _ _).trans (equivFa_heq A B γ f g b fe.val).symm)
    (by
      have hcast1 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₁.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›.symm) z))
              (Y₂.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J) z) := by rintro _ _ rfl _; rfl
      refine (hcast1 _ _ hB fe.path).trans (fe.path1.trans ?_)
      change HEq b (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hB.symm) b)
      exact (cast_heq _ _).symm)

/-- Convert a `FiberElem` to an element of `fibUAtEquivFibTy A B` via `pathToSwan`. -/
def equivToFib {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.fiber (𝟙 J) :=
  have hA : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
  let a' : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J) :=
    cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA.symm) fe.val
  fibUAtSigMk (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) a' (equivToFibSw A B γ f g b fe)

/-- Convert an element of `fibUAtEquivFibTy A B` back to a `FiberElem` via `swanToPath`. -/
def equivOfFib {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (x : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.fiber (𝟙 J)) :
    FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b :=
  have hA : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
  have hB : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  let A_fb := dB ≫ dF ≫ A
  let B_fb := dB ≫ dF ≫ B
  let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
  have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
  let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  let b_a := fibUAt.{0, 4}.disp A_fb ≫ fibUAt.{0, 4}.var (dF ≫ B)
  have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    fibUAtUnLam_tp (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    (Category.assoc _ _ _).trans (congrArg (fibUAt.{0, 4}.disp A_fb ≫ ·) (fibUAt.{0, 4}.var_tp (dF ≫ B)))
  let sw := fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) x
  let p := fibUAtIdVal fa b_a hfa hba ⟨equivPt A B γ f g b, x.1⟩ sw
  { val := cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA) x.1
    path := cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) hB) p
    path0 := by
      have hcast0 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₂.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z))
              (Y₁.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J) z) := by rintro _ _ rfl _; rfl
      refine (hcast0 _ _ hB p).trans ((fibUAtIdVal_path0 fa b_a hfa hba ⟨equivPt A B γ f g b, x.1⟩ sw).trans ?_)
      have h1 := equivFa_heq A B γ f g b (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA) x.1)
      have h2 : cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA.symm)
          (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hA) x.1) = x.1 := by
        rw [cast_cast, cast_eq]
      have h3 : ∀ (a₁ a₂ : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J)) (_ : a₁ = a₂),
          HEq (fa.app (op J) ⟨equivPt A B γ f g b, a₁⟩).down.2
              (fa.app (op J) ⟨equivPt A B γ f g b, a₂⟩).down.2 := by rintro _ _ rfl; rfl
      exact (h3 _ _ h2.symm).trans (h1.trans (cast_heq _ _).symm)
    path1 := by
      have hcast1 : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₂.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z))
              (Y₁.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J) z) := by rintro _ _ rfl _; rfl
      refine (hcast1 _ _ hB p).trans ((fibUAtIdVal_path1 fa b_a hfa hba ⟨equivPt A B γ f g b, x.1⟩ sw).trans ?_)
      change HEq (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hB.symm) b) b
      exact cast_heq _ _ }

private theorem fibUAtIdVal_sigSndAt_mk {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    {B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty}
    (a₀ a₁ : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Tm)
    (h₀ : a₀ ≫ fibUAt.{0, 4}.tp = B) (h₁ : a₁ ≫ fibUAt.{0, 4}.tp = B)
    {I : CubeCat} (γ : Γ.obj (op I))
    (a : (A.app (op I) γ).down.fam.fiber (𝟙 I))
    (p : (B.app (op I) ⟨γ, a⟩).down.fam.fiber (CubeCat.wk I ≫ 𝟙 I))
    (hp0 : HEq ((B.app (op I) ⟨γ, a⟩).down.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₀.app (op I) ⟨γ, a⟩).down.2)
    (hp1 : HEq ((B.app (op I) ⟨γ, a⟩).down.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) p)
        (a₁.app (op I) ⟨γ, a⟩).down.2) :
    fibUAtIdVal a₀ a₁ h₀ h₁ ⟨γ, a⟩
      (fibUAtSigSndAt (fibUAtId a₀ a₁ h₀ h₁) γ
        (fibUAtSigMk (fibUAtId a₀ a₁ h₀ h₁) γ a (fibUAtIdMk a₀ a₁ h₀ h₁ ⟨γ, a⟩ p hp0 hp1))) = p := by
  rw [fibUAtSigSndAt_mk, fibUAtIdVal_mk]

theorem equivOfFib_toFib {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    equivOfFib A B γ f g b (equivToFib A B γ f g b fe) = fe := by
  apply FiberElem.ext
  · exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  · refine eq_of_heq ((cast_heq _ _).trans ?_)
    let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
    let dF := fibUAt.{0, 4}.disp Arr
    let dB := fibUAt.{0, 4}.disp (dF ≫ B)
    let A_fb := dB ≫ dF ≫ A
    let B_fb := dB ≫ dF ≫ B
    let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
    have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
    let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
    let b_a := fibUAt.{0, 4}.disp A_fb ≫ fibUAt.{0, 4}.var (dF ≫ B)
    have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
      fibUAtUnLam_tp (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
    have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
      (Category.assoc _ _ _).trans (congrArg (fibUAt.{0, 4}.disp A_fb ≫ ·) (fibUAt.{0, 4}.var_tp (dF ≫ B)))
    have hval : fibUAtIdVal fa b_a hfa hba ⟨equivPt A B γ f g b, _⟩
        (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) (equivToFib A B γ f g b fe)) =
        cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J))
          (congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)).symm) fe.path :=
      fibUAtIdVal_sigSndAt_mk fa b_a hfa hba (equivPt A B γ f g b) _ _
        (fibUAtIdVal_path0 fa b_a hfa hba _ (equivToFibSw A B γ f g b fe))
        (fibUAtIdVal_path1 fa b_a hfa hba _ (equivToFibSw A B γ f g b fe))
    exact (heq_of_eq hval).trans (cast_heq _ _)

theorem equivToFib_restr {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (fe : FiberElem (A.app (op I) γ).down.fam (B.app (op I) γ).down.fam (famMapOfSemanticFn A B γ f) g b) :
    HEq (((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.restr h (𝟙 J) (equivToFib A B γ f g b fe))
        (equivToFib A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h)) := by
  have hAJ : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
  have hAK : (A.app (op K) (Γ.map (h ≫ g).op γ)).down = (A.app (op I) γ).down.pull (h ≫ g) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality (h ≫ g).op) γ)
  have hBJ : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  have hBK : (B.app (op K) (Γ.map (h ≫ g).op γ)).down = (B.app (op I) γ).down.pull (h ≫ g) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality (h ≫ g).op) γ)
  have hcastA : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (𝟙 J)),
      HEq (Y₁.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›.symm) z))
          (Y₂.fam.restr h (𝟙 J) z) := by rintro _ _ rfl _; rfl
  have hpt := equivPt_nat A B γ f h g b
  let aJ' : (A.app (op J) (Γ.map g.op γ)).down.fam.fiber (𝟙 J) :=
    cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) hAJ.symm) fe.val
  let aK' : (A.app (op K) (Γ.map (h ≫ g).op γ)).down.fam.fiber (𝟙 K) :=
    cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K)) hAK.symm) ((A.app (op I) γ).down.fam.restr h g fe.val)
  have ha_nat : HEq ((A.app (op J) (Γ.map g.op γ)).down.fam.restr h (𝟙 J) aJ') aK' :=
    (hcastA _ _ hAJ fe.val).trans (cast_heq _ _).symm
  let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  let dF := fibUAt.{0, 4}.disp Arr
  let dB := fibUAt.{0, 4}.disp (dF ≫ B)
  let A_fb := dB ≫ dF ≫ A
  let B_fb := dB ≫ dF ≫ B
  let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
  have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
  let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  let b_a := fibUAt.{0, 4}.disp A_fb ≫ fibUAt.{0, 4}.var (dF ≫ B)
  have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    fibUAtUnLam_tp (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
  have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
    (Category.assoc _ _ _).trans (congrArg (fibUAt.{0, 4}.disp A_fb ≫ ·) (fibUAt.{0, 4}.var_tp (dF ≫ B)))
  have hsig_pt : ∀ (p₁ p₂ : (fibUAt.{0, 4}.ext (dF ≫ B)).obj (op K)) (_ : p₁ = p₂)
      (a₁ : (A_fb.app (op K) p₁).down.fam.fiber (𝟙 K))
      (a₂ : (A_fb.app (op K) p₂).down.fam.fiber (𝟙 K)) (_ : HEq a₁ a₂)
      (s₁ : ((fibUAtEquivFibIdTy A B).app (op K) ⟨p₁, a₁⟩).down.fam.fiber (𝟙 K))
      (s₂ : ((fibUAtEquivFibIdTy A B).app (op K) ⟨p₂, a₂⟩).down.fam.fiber (𝟙 K)),
      HEq s₁ s₂ →
      HEq (fibUAtSigMk (fibUAtEquivFibIdTy A B) p₁ a₁ s₁)
          (fibUAtSigMk (fibUAtEquivFibIdTy A B) p₂ a₂ s₂) := by
    rintro _ _ rfl _ _ ha _ _ hs; cases eq_of_heq ha; cases eq_of_heq hs; rfl
  have hpt_ext : (fibUAt.{0, 4}.ext A_fb).map h.op ⟨equivPt A B γ f g b, aJ'⟩ =
      ⟨equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b), aK'⟩ := by
    refine Sigma.ext hpt ?_
    exact (cast_heq _ _).trans ha_nat
  have hsw_nat : HEq
      (((fibUAtEquivFibIdTy A B).app (op J) ⟨equivPt A B γ f g b, aJ'⟩).down.fam.restr h (𝟙 J)
        (equivToFibSw A B γ f g b fe))
      (equivToFibSw A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h)) := by
    have hsw_ext : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A_fb).obj (op K)) (_ : q₁ = q₂)
        (s₁ : ((fibUAtId fa b_a hfa hba).app (op K) q₁).down.fam.fiber (𝟙 K))
        (s₂ : ((fibUAtId fa b_a hfa hba).app (op K) q₂).down.fam.fiber (𝟙 K)),
        HEq (fibUAtIdVal fa b_a hfa hba q₁ s₁) (fibUAtIdVal fa b_a hfa hba q₂ s₂) →
        s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl s₁ s₂ hp hc
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hc))
    have hp_nat : HEq
        ((B.app (op J) (Γ.map g.op γ)).down.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J)
          (fibUAtIdVal fa b_a hfa hba ⟨equivPt A B γ f g b, aJ'⟩ (equivToFibSw A B γ f g b fe)))
        (fibUAtIdVal fa b_a hfa hba ⟨equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b), aK'⟩
          (equivToFibSw A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h))) := by
      have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₂.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
          HEq (Y₁.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J)
                (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›.symm) z))
              (Y₂.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J) z) := by rintro _ _ rfl _; rfl
      exact (hcast _ _ hBJ fe.path).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    have h1 := fibUAtIdMk_restr_heq fa b_a hfa hba h ⟨equivPt A B γ f g b, aJ'⟩
      (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) hBJ.symm) fe.path)
      (fibUAtIdVal_path0 fa b_a hfa hba ⟨equivPt A B γ f g b, aJ'⟩ (equivToFibSw A B γ f g b fe))
      (fibUAtIdVal_path1 fa b_a hfa hba ⟨equivPt A B γ f g b, aJ'⟩ (equivToFibSw A B γ f g b fe))
      (cast (congrArg (fun q => ((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K)) hpt_ext.symm)
        (cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (CubeCat.wk K ≫ 𝟙 K)) hBK.symm) (fe.restr h).path))
      (by
        have haux : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A_fb).obj (op K)) (_ : q₁ = q₂)
            (z : ((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₂).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K)),
            HEq (((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₁).down.fam.restr (CubeCat.face0 K) (CubeCat.wk K ≫ 𝟙 K)
                  (cast (congrArg (fun q => ((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K)) ‹q₁ = q₂›.symm) z))
                (fa.app (op K) q₁).down.2 ↔
            HEq (((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₂).down.fam.restr (CubeCat.face0 K) (CubeCat.wk K ≫ 𝟙 K) z)
                (fa.app (op K) q₂).down.2 := by rintro _ _ rfl _; exact Iff.rfl
        exact (haux _ _ hpt_ext _).mpr (fibUAtIdVal_path0 fa b_a hfa hba _ (equivToFibSw A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h))))
      (by
        have haux : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A_fb).obj (op K)) (_ : q₁ = q₂)
            (z : ((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₂).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K)),
            HEq (((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₁).down.fam.restr (CubeCat.face1 K) (CubeCat.wk K ≫ 𝟙 K)
                  (cast (congrArg (fun q => ((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q).down.fam.fiber (CubeCat.wk K ≫ 𝟙 K)) ‹q₁ = q₂›.symm) z))
                (b_a.app (op K) q₁).down.2 ↔
            HEq (((fibUAt.{0, 4}.disp A_fb ≫ B_fb).app (op K) q₂).down.fam.restr (CubeCat.face1 K) (CubeCat.wk K ≫ 𝟙 K) z)
                (b_a.app (op K) q₂).down.2 := by rintro _ _ rfl _; exact Iff.rfl
        exact (haux _ _ hpt_ext _).mpr (fibUAtIdVal_path1 fa b_a hfa hba _ (equivToFibSw A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h))))
      (hp_nat.trans (cast_heq _ _).symm)
    exact h1.trans (hsw_ext _ _ hpt_ext _ _ (cast_heq _ _) (by ext ρ; rfl))
  let aK_pt : (A_fb.app (op K) ((fibUAt.{0, 4}.ext (dF ≫ B)).map h.op (equivPt A B γ f g b))).down.fam.fiber (𝟙 K) :=
    cast (congrArg (fun p => (A_fb.app (op K) p).down.fam.fiber (𝟙 K)) hpt.symm) aK'
  have hpt_ext_eq : (⟨(fibUAt.{0, 4}.ext (dF ≫ B)).map h.op (equivPt A B γ f g b), aK_pt⟩ : (fibUAt.{0, 4}.ext A_fb).obj (op K)) =
      ⟨equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b), aK'⟩ :=
    Sigma.ext hpt (cast_heq _ _)
  refine (fibUAtSigMk_restr_heq (fibUAtEquivFibIdTy A B) h (equivPt A B γ f g b) aJ' (equivToFibSw A B γ f g b fe) aK_pt
    (cast (congrArg (fun q => ((fibUAtEquivFibIdTy A B).app (op K) q).down.fam.fiber (𝟙 K)) hpt_ext_eq.symm)
      (equivToFibSw A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) (fe.restr h)))
    (ha_nat.trans (cast_heq _ _).symm) (hsw_nat.trans (cast_heq _ _).symm)).trans
    (hsig_pt _ _ hpt aK_pt aK' (cast_heq _ _) _ _ (cast_heq _ _))

theorem equivOfFib_restr {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I J K : CubeCat} (γ : Γ.obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : K ⟶ J) (g : J ⟶ I) (b : (B.app (op I) γ).down.fam.fiber g)
    (x : ((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.fiber (𝟙 J))
    (xK : ((fibUAtEquivFibTy A B).app (op K) (equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b))).down.fam.fiber (𝟙 K))
    (hx' : HEq xK (((fibUAtEquivFibTy A B).app (op J) (equivPt A B γ f g b)).down.fam.restr h (𝟙 J) x)) :
    equivOfFib A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b) xK =
      (equivOfFib A B γ f g b x).restr h := by
  have hAJ : (A.app (op J) (Γ.map g.op γ)).down = (A.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality g.op) γ)
  have hBJ : (B.app (op J) (Γ.map g.op γ)).down = (B.app (op I) γ).down.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  have hpt := equivPt_nat A B γ f h g b
  have hfst : HEq xK.1 ((A.app (op J) (Γ.map g.op γ)).down.fam.restr h (𝟙 J) x.1) := by
    have h1 := fibUAtSig_fst_heq (fibUAtEquivFibIdTy A B) h (equivPt A B γ f g b) x
      (cast (congrArg (fun p => ((fibUAtEquivFibTy A B).app (op K) p).down.fam.fiber (𝟙 K)) hpt.symm) xK)
      ((cast_heq _ _).trans hx')
    have h2 : ∀ (p₁ p₂ : _) (_ : p₁ = p₂)
        (z₁ : ((fibUAtEquivFibTy A B).app (op K) p₁).down.fam.fiber (𝟙 K))
        (z₂ : ((fibUAtEquivFibTy A B).app (op K) p₂).down.fam.fiber (𝟙 K)),
        HEq z₁ z₂ → HEq z₁.1 z₂.1 := by rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
    exact (h2 _ _ hpt.symm _ _ (cast_heq _ _).symm).trans h1
  apply FiberElem.ext
  · refine eq_of_heq ((cast_heq _ _).trans (hfst.trans ?_))
    have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (𝟙 J)),
        HEq (Y₁.fam.restr h (𝟙 J) z)
            (Y₂.fam.restr h (𝟙 J) (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (𝟙 J)) ‹Y₁ = Y₂›) z)) := by
      rintro _ _ rfl _; rfl
    exact hcast _ _ hAJ x.1
  · refine eq_of_heq ((cast_heq _ _).trans ?_)
    have hs2 : HEq
        (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b)) xK)
        (((fibUAtEquivFibIdTy A B).app (op J) ⟨equivPt A B γ f g b, x.1⟩).down.fam.restr h (𝟙 J)
          (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) x)) := by
      have h1 := fibUAtSig_sndAt_heq (fibUAtEquivFibIdTy A B) h (equivPt A B γ f g b) x
        (cast (congrArg (fun p => ((fibUAtEquivFibTy A B).app (op K) p).down.fam.fiber (𝟙 K)) hpt.symm) xK)
        ((cast_heq _ _).trans hx')
      have h2 : ∀ (p₁ p₂ : _) (_ : p₁ = p₂)
          (z₁ : ((fibUAtEquivFibTy A B).app (op K) p₁).down.fam.fiber (𝟙 K))
          (z₂ : ((fibUAtEquivFibTy A B).app (op K) p₂).down.fam.fiber (𝟙 K)),
          HEq z₁ z₂ → HEq (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) p₁ z₁) (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) p₂ z₂) := by
        rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      exact (h2 _ _ hpt.symm _ _ (cast_heq _ _).symm).trans h1
    let Arr := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
    let dF := fibUAt.{0, 4}.disp Arr
    let dB := fibUAt.{0, 4}.disp (dF ≫ B)
    let A_fb := dB ≫ dF ≫ A
    let B_fb := dB ≫ dF ≫ B
    let f_fb := dB ≫ fibUAt.{0, 4}.var Arr
    have hfb_tp := fibUAtIsEquiv_fb_tp (dF ≫ A) (dF ≫ B) (fibUAt.{0, 4}.var Arr) (fibUAtEquiv_f_tp A B)
    let fa := fibUAtUnLam (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
    let b_a := fibUAt.{0, 4}.disp A_fb ≫ fibUAt.{0, 4}.var (dF ≫ B)
    have hfa : fa ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
      fibUAtUnLam_tp (fibUAt.{0, 4}.disp A_fb ≫ B_fb) f_fb hfb_tp
    have hba : b_a ≫ fibUAt.{0, 4}.tp = fibUAt.{0, 4}.disp A_fb ≫ B_fb :=
      (Category.assoc _ _ _).trans (congrArg (fibUAt.{0, 4}.disp A_fb ≫ ·) (fibUAt.{0, 4}.var_tp (dF ≫ B)))
    have hpt_ext : (fibUAt.{0, 4}.ext A_fb).map h.op ⟨equivPt A B γ f g b, x.1⟩ =
        ⟨equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b), xK.1⟩ := by
      refine Sigma.ext hpt ?_
      exact (cast_heq _ _).trans hfst.symm
    have hsw' : HEq
        (((fibUAtId fa b_a hfa hba).app (op J) ⟨equivPt A B γ f g b, x.1⟩).down.fam.restr h (𝟙 J)
          (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) x))
        (cast (congrArg (fun q => ((fibUAtId fa b_a hfa hba).app (op K) q).down.fam.fiber (𝟙 K)) hpt_ext.symm)
          (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f (h ≫ g) ((B.app (op I) γ).down.fam.restr h g b)) xK)) :=
      hs2.symm.trans (cast_heq _ _).symm
    have hp1 := fibUAtIdVal_restr_heq fa b_a hfa hba h ⟨equivPt A B γ f g b, x.1⟩
      (fibUAtSigSndAt (fibUAtEquivFibIdTy A B) (equivPt A B γ f g b) x) _ hsw'
    have hp2 : ∀ (q₁ q₂ : (fibUAt.{0, 4}.ext A_fb).obj (op K)) (_ : q₁ = q₂)
        (s₁ : ((fibUAtId fa b_a hfa hba).app (op K) q₁).down.fam.fiber (𝟙 K))
        (s₂ : ((fibUAtId fa b_a hfa hba).app (op K) q₂).down.fam.fiber (𝟙 K)),
        HEq s₁ s₂ → HEq (fibUAtIdVal fa b_a hfa hba q₁ s₁) (fibUAtIdVal fa b_a hfa hba q₂ s₂) := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    have hp := (hp2 _ _ hpt_ext _ _ (cast_heq _ _)).symm.trans hp1.symm
    refine hp.trans ?_
    have hcast : ∀ (Y₁ Y₂ : FibFam.{0} J) (_ : Y₁ = Y₂) (z : Y₁.fam.fiber (CubeCat.wk J ≫ 𝟙 J)),
        HEq (Y₁.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J) z)
            (Y₂.fam.restr (cubeLift h) (CubeCat.wk J ≫ 𝟙 J)
              (cast (congrArg (fun Y : FibFam.{0} J => Y.fam.fiber (CubeCat.wk J ≫ 𝟙 J)) ‹Y₁ = Y₂›) z)) := by
      rintro _ _ rfl _; rfl
    exact (hcast _ _ hBJ _).trans (cast_heq _ _).symm

/-- Construct `ContrFiberData` from a semantic equivalence `e` in `fibUAtEquiv A B`! -/
def contrFiberDataOfSemanticEquiv {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (e : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I)) :
    ContrFiberData (A.app (op I) γ).down (B.app (op I) γ).down where
  toMap := famMapOfSemanticFn A B γ e.1
  fib g b := ((fibUAtEquivFibTy A B).app (op _) (equivPt A B γ e.1 g b)).down
  fib_pull h g b := by
    rw [← equivPt_nat A B γ e.1 h g b]
    exact congrArg ULift.down (ConcreteCategory.congr_hom ((fibUAtEquivFibTy A B).naturality h.op) (equivPt A B γ e.1 g b))
  toFib g b fe := equivToFib A B γ e.1 g b fe
  ofFib g b x := equivOfFib A B γ e.1 g b x
  ofFib_toFib g b fe := equivOfFib_toFib A B γ e.1 g b fe
  toFib_restr h g b fe := equivToFib_restr A B γ e.1 h g b fe
  ofFib_restr h g b x := equivOfFib_restr A B γ e.1 h g b x _ (cast_heq _ _)
  contr g b := fibUAtSigPiContr (fibUAtEquivFibTy A B) γ e g b
  contr_natural h g b := fibUAtSigPiContr_nat (fibUAtEquivFibTy A B) γ e h g b

/-- Convert a semantic equivalence `e` in `fibUAtEquiv A B` into a `CubicalEquiv A_I B_I`! -/
def cubicalEquivOfSemanticEquiv {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (e : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I)) :
    CubicalEquiv (A.app (op I) γ).down (B.app (op I) γ).down :=
  cubicalEquivOfContrFibers (contrFiberDataOfSemanticEquiv A B γ e)

theorem contrFiberData_heq {I : CubeCat}
    {A₁ A₂ B₁ B₂ : FibFam.{0} I} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (D₁ : ContrFiberData A₁ B₁) (D₂ : ContrFiberData A₂ B₂)
    (hMap : HEq D₁.toMap D₂.toMap)
    (hFib : ∀ {J : CubeCat} (g : J ⟶ I) (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g),
      HEq b₁ b₂ → D₁.fib g b₁ = D₂.fib g b₂)
    (hTo : ∀ {J : CubeCat} (g : J ⟶ I) (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g) (_ : HEq b₁ b₂)
      (fe₁ : FiberElem A₁.fam B₁.fam D₁.toMap g b₁) (fe₂ : FiberElem A₂.fam B₂.fam D₂.toMap g b₂),
      HEq fe₁ fe₂ → HEq (D₁.toFib g b₁ fe₁) (D₂.toFib g b₂ fe₂))
    (hOf : ∀ {J : CubeCat} (g : J ⟶ I) (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g) (_ : HEq b₁ b₂)
      (x₁ : (D₁.fib g b₁).fam.fiber (𝟙 J)) (x₂ : (D₂.fib g b₂).fam.fiber (𝟙 J)),
      HEq x₁ x₂ → HEq (D₁.ofFib g b₁ x₁) (D₂.ofFib g b₂ x₂))
    (hContr : ∀ {J : CubeCat} (g : J ⟶ I) (b₁ : B₁.fam.fiber g) (b₂ : B₂.fam.fiber g),
      HEq b₁ b₂ → HEq (D₁.contr g b₁) (D₂.contr g b₂)) :
    HEq D₁ D₂ := by
  subst hA; subst hB
  cases D₁ with | mk m1 f1 fp1 t1 o1 ot1 tr1 or1 c1 cn1 =>
  cases D₂ with | mk m2 f2 fp2 t2 o2 ot2 tr2 or2 c2 cn2 =>
  cases eq_of_heq hMap
  have hf : @f1 = @f2 := by funext J g b; exact hFib g b b HEq.rfl
  subst hf
  have ht : @t1 = @t2 := by funext J g b fe; exact eq_of_heq (hTo g b b HEq.rfl fe fe HEq.rfl)
  have ho : @o1 = @o2 := by funext J g b x; exact eq_of_heq (hOf g b b HEq.rfl x x HEq.rfl)
  have hc : @c1 = @c2 := by funext J g b; exact eq_of_heq (hContr g b b HEq.rfl)
  subst ht; subst ho; subst hc
  rfl

theorem fibUAt_restr_comp_heq {Γ : cSet.{4}} (X : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K J : CubeCat} (σ : K ⟶ I) (g : J ⟶ K) (γ : Γ.obj (op I))
    (x : (X.app (op I) γ).down.fam.fiber (𝟙 I))
    (x' : (X.app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hx : HEq ((X.app (op I) γ).down.fam.restr σ (𝟙 I) x) x') :
    HEq ((X.app (op I) γ).down.fam.restr (g ≫ σ) (𝟙 I) x)
        ((X.app (op K) (Γ.map σ.op γ)).down.fam.restr g (𝟙 K) x') := by
  have hX' : (X.app (op K) (Γ.map σ.op γ)).down = (X.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (X.naturality σ.op) γ)
  have hcomp := (X.app (op I) γ).down.fam.restr_comp g σ (𝟙 I) x
  have haux : ∀ (Y₁ Y₂ : HSFam.{0} K) (_ : Y₁ = Y₂) (z₁ : Y₁.fiber (𝟙 K)) (z₂ : Y₂.fiber (𝟙 K)),
      HEq z₁ z₂ → HEq (Y₁.restr g (𝟙 K) z₁) (Y₂.restr g (𝟙 K) z₂) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  exact (heq_of_eq hcomp).trans (haux _ _ (congrArg FibFam.fam hX').symm _ _ hx)

theorem fibUAtPi_restr_eval_heq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (P : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {I K J : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I))
    (q : ((fibUAtPi P).app (op I) γ).down.fam.fiber (𝟙 I))
    (q' : ((fibUAtPi P).app (op K) (Γ.map σ.op γ)).down.fam.fiber (𝟙 K))
    (hq : HEq (((fibUAtPi P).app (op I) γ).down.fam.restr σ (𝟙 I) q) q')
    (g : J ⟶ K) (a₁ : (A.app (op I) γ).down.fam.fiber (g ≫ σ))
    (a₂ : (A.app (op K) (Γ.map σ.op γ)).down.fam.fiber g) (ha : HEq a₁ a₂) :
    HEq (q.1 (g ≫ σ) a₁) (q'.1 g a₂) := by
  have hA' : (A.app (op K) (Γ.map σ.op γ)).down = (A.app (op I) γ).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
  have hDfam : ∀ {X₁ X₂ : FibFam.{0} K} (_ : X₁ = X₂) (D₁ : DepFibFam.{0} X₁) (D₂ : DepFibFam.{0} X₂),
      HEq D₁ D₂ → HEq D₁.fam D₂.fam := by rintro _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
  have hD : HEq ((fibUAtDepHSFam P I γ).pull σ) (fibUAtDepHSFam P K (Γ.map σ.op γ)) :=
    hDfam hA'.symm _ _ (fibUAtDepFibFam_pull P σ γ).symm
  have haux : ∀ (A₁ A₂ : HSFam.{0} K) (_ : A₁ = A₂)
      (D₁ : DepHSFam.{0} A₁) (D₂ : DepHSFam.{0} A₂) (_ : HEq D₁ D₂)
      (u₁ : (pshPiFam A₁ D₁).fiber (𝟙 K)) (u₂ : (pshPiFam A₂ D₂).fiber (𝟙 K)) (_ : HEq u₁ u₂)
      (x₁ : A₁.fiber g) (x₂ : A₂.fiber g) (_ : HEq x₁ x₂),
      HEq (u₁.1 g x₁) (u₂.1 g x₂) := by
    rintro _ _ rfl _ _ hD' _ _ hu _ _ hx; cases eq_of_heq hD'; cases eq_of_heq hu; cases eq_of_heq hx; rfl
  have h1 := pshPiFam_restr_app_heq (A := (A.app (op I) γ).down.fam) (D := fibUAtDepHSFam P I γ) σ g q a₁
  exact h1.symm.trans (haux _ _ (congrArg FibFam.fam hA').symm _ _ hD _ _ hq a₁ a₂ ha)

end

end Cubical
