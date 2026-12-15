module

public import HoTTLean.Cubical.CubicalSuspension
public import HoTTLean.Cubical.CubicalFunextBridge

/-!
# Closed Semantic Witnesses & Syntactic Bridges for Cubical HITs (`S¹` & `S²`) in `cubicalUHomSeq`

Wires the M4.7 Kan-fibrant cubical higher inductive types into `Cubical.cubicalUHomSeq`:
1. **The Cubical Circle `S¹ : Type 0`** (`cubicalS1Code`, `cubicalS1BaseWitness`,
   `cubicalS1LoopWitness`) with universe-polymorphic non-dependent eliminator
   `cubicalS1RecTerm` (strict `cubicalS1RecTerm_base` β-rule!), yielding closed witnesses at
   both level 0 (`S1.rec₀`, `S1.rec₀_base`) and level 1 (`S1.rec₁`, `S1.rec₁_base` —
   eliminating into `Type 0` so `S1 → Type 0` can consume untruncated `ua₀`!).
2. **The Cubical 2-Sphere `S² : Type 0`** (`cubicalS2Code`, `cubicalS2NorthWitness`,
   `cubicalS2SouthWitness`, `cubicalS2MeridWitness : S¹ → Identity S² north south`) —
   a genuine 2-dimensional HIT compiled into `cSet.{4}`!
3. **`Interpretation.ofType` bridges** for all 11 HIT axioms so any `Interpretation` into
   `Cubical.cubicalUHomSeq` validates them jointly alongside `funext₀₀` and untruncated `ua₀`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

/-! ## 1. Constant Semantic Types & Terms for `S¹` and `S²` -/

/-- Constant semantic type `cubicalS1 : Γ ⟶ fibUAt.{0, w}.Ty` over any context `Γ : cSet.{max 1 w}`. -/
def cubicalS1Ty.{w} (Γ : cSet.{max 1 w}) : Γ ⟶ fibUAt.{0, w}.Ty where
  app I := TypeCat.ofHom fun _ => ULift.up (cubicalS1.pull (CubeCat.toZero I.unop))
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    change cubicalS1.pull (CubeCat.toZero J.unop) =
      (cubicalS1.pull (CubeCat.toZero I.unop)).pull f.unop
    rw [← FibFam.pull_comp]
    exact congrArg cubicalS1.pull (cubeCat_toZero_eq _ _)

theorem cubicalS1Ty_comp.{w} {Δ Γ : cSet.{max 1 w}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS1Ty.{w} Γ = cubicalS1Ty.{w} Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl

/-- Closed universe code `S¹ : Type 0` in `cubicalUHomSeq[1].Tm`. -/
def cubicalS1Code : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalUHomSeq.code (by get_elem_tactic) (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)

theorem cubicalS1Code_tp :
    cubicalS1Code ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU _ :=
  cubicalUHomSeq.code_tp (i := 0) (by get_elem_tactic) (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)

theorem cubicalS1Code_el {Γ : cSet.{4}} :
    cubicalUHomSeq.el (i := 0) (by get_elem_tactic)
      (ChosenTerminal.isTerminal.from Γ ≫ cubicalS1Code)
      ((Category.assoc _ _ _).trans
        ((congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·) cubicalS1Code_tp).trans
          ((cubicalUHomSeq.homSucc 0).comp_wkU _))) =
      cubicalS1Ty.{4} Γ := by
  rw [← cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) (ChosenTerminal.isTerminal.from Γ) cubicalS1Code cubicalS1Code_tp]
  exact (congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·)
    (cubicalUHomSeq.el_code (i := 0) (by get_elem_tactic) (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1))).trans
    (cubicalS1Ty_comp (ChosenTerminal.isTerminal.from Γ))

/-- Constant semantic term `S¹.base : Γ ⟶ fibUAt.{0, w}.Tm`. -/
def cubicalS1BaseTm.{w} (Γ : cSet.{max 1 w}) : Γ ⟶ fibUAt.{0, w}.Tm where
  app I := TypeCat.ofHom fun _ =>
    ULift.up ⟨cubicalS1.pull (CubeCat.toZero I.unop), cubicalS1Base⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS1.pull (CubeCat.toZero J.unop) =
        (cubicalS1.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS1.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalS1Base (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS1.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS1Base)
    rw [cubicalS1Base_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS1BaseTm_tp.{w} (Γ : cSet.{max 1 w}) :
    cubicalS1BaseTm.{w} Γ ≫ fibUAt.{0, w}.tp = cubicalS1Ty.{w} Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

theorem cubicalS1BaseTm_comp.{w} {Δ Γ : cSet.{max 1 w}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS1BaseTm.{w} Γ = cubicalS1BaseTm.{w} Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl

/-- Closed semantic witness for `S¹.base : S¹`. -/
def cubicalS1BaseWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS1BaseTm.{4} cubicalUHomSeq.nilCObj.1

theorem cubicalS1BaseWitness_tp :
    cubicalS1BaseWitness ≫ cubicalUHomSeq[0].tp = cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1 :=
  cubicalS1BaseTm_tp.{4} _

/-- The loop of `cubicalS1.pull (CubeCat.toZero I)` as a `SwanIdElem` over `𝟙 I`. -/
def cubicalS1LoopSwanAt (I : CubeCat) :
    SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base cubicalS1Base (𝟙 I) :=
  ⟨(⟨cubicalS1Loop (f := (CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.toZero I) (CubeCat.snd I CubeCat.one 0),
    ⟨by
      dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Loop_restr]
      have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
      rw [h0, cubicalS1Loop_bot, cubicalS1Base_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _),
    by
      dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Loop_restr]
      have h1 : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
      rw [h1, cubicalS1Loop_top, cubicalS1Base_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩,
    Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

/-- Constant semantic term `S¹.loop : Identity S¹ S¹.base S¹.base` in `cubicalUHomSeq[0].Tm`. -/
def cubicalS1LoopTm (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun _ =>
    ULift.up ⟨fibSwanIdFam (cubicalS1.pull (CubeCat.toZero I.unop)) cubicalS1Base cubicalS1Base,
      cubicalS1LoopSwanAt I.unop⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    have hty : ((fibUAtId (cubicalS1BaseTm.{4} Γ) (cubicalS1BaseTm.{4} Γ)
          (cubicalS1BaseTm_tp.{4} Γ) (cubicalS1BaseTm_tp.{4} Γ)).app J (Γ.map f γ)).down =
        ((fibUAtId (cubicalS1BaseTm.{4} Γ) (cubicalS1BaseTm.{4} Γ)
          (cubicalS1BaseTm_tp.{4} Γ) (cubicalS1BaseTm_tp.{4} Γ)).app I γ).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom
        ((fibUAtId (cubicalS1BaseTm.{4} Γ) (cubicalS1BaseTm.{4} Γ)
          (cubicalS1BaseTm_tp.{4} Γ) (cubicalS1BaseTm_tp.{4} Γ)).naturality f) γ)
    refine Sigma.ext hty ?_
    have hpull_eq : cubicalS1.pull (CubeCat.toZero J.unop) =
        (cubicalS1.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS1.pull (cubeCat_toZero_eq _ _)
    have hs : ∀ (X₁ X₂ : FibFam.{0} J.unop) (_ : X₁ = X₂)
        (a₁ b₁ : X₁.fam.fiber (𝟙 J.unop)) (a₂ b₂ : X₂.fam.fiber (𝟙 J.unop))
        (_ : HEq a₁ a₂) (_ : HEq b₁ b₂)
        (s₁ : SwanIdElem X₁.fam a₁ b₁ (𝟙 J.unop)) (s₂ : SwanIdElem X₂.fam a₂ b₂ (𝟙 J.unop)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ _ _ ha hb s₁ s₂ hp hc
      cases eq_of_heq ha; cases eq_of_heq hb
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hc))
    have hba : HEq (cubicalS1Base (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
        ((cubicalS1.pull (CubeCat.toZero I.unop)).fam.restr f.unop (𝟙 I.unop) cubicalS1Base) := by
      dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Base_restr]
      have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    refine hs _ _ hpull_eq _ _ _ _ hba hba _ _ ?_ rfl
    change HEq (cubicalS1Loop (f := (CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ CubeCat.toZero J.unop) (CubeCat.snd J.unop CubeCat.one 0))
      ((fibSwanIdFam (cubicalS1.pull (CubeCat.toZero I.unop)) cubicalS1Base cubicalS1Base).fam.restr f.unop (𝟙 I.unop)
        (cubicalS1LoopSwanAt I.unop)).1.1.1
    dsimp only [cubicalS1LoopSwanAt, fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    rw [cubicalS1Loop_restr]
    have hsnd : FreeDM.subst (cubeLift f.unop) (CubeCat.snd I.unop CubeCat.one 0) =
        CubeCat.snd J.unop CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk J.unop ≫ f.unop) (CubeCat.snd J.unop CubeCat.one)) 0
    rw [hsnd]
    have hc : ∀ (u₁ u₂ : CubeCat.prod J.unop CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalS1Loop (f := u₁) (CubeCat.snd J.unop CubeCat.one 0))
            (cubicalS1Loop (f := u₂) (CubeCat.snd J.unop CubeCat.one 0)) := by rintro _ _ rfl; rfl
    exact (hc _ _ (cubeCat_toZero_eq _ _)).trans (cast_heq _ _).symm

theorem cubicalS1LoopTm_tp (Γ : cSet.{4}) :
    cubicalS1LoopTm Γ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0).Id (cubicalS1BaseTm.{4} Γ) (cubicalS1BaseTm.{4} Γ)
        (cubicalS1BaseTm_tp.{4} Γ) (cubicalS1BaseTm_tp.{4} Γ) := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

/-- Closed semantic witness for `S¹.loop : Identity S¹ S¹.base S¹.base`. -/
def cubicalS1LoopWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS1LoopTm cubicalUHomSeq.nilCObj.1

theorem cubicalS1LoopWitness_tp :
    cubicalS1LoopWitness ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0).Id cubicalS1BaseWitness cubicalS1BaseWitness
        cubicalS1BaseWitness_tp cubicalS1BaseWitness_tp :=
  cubicalS1LoopTm_tp _

/-! ### The Cubical 2-Sphere `S² := cubicalSusp cubicalS1.fam` -/

/-- Constant semantic type `cubicalS2 : Γ ⟶ fibUAt.{0, 4}.Ty` over any context `Γ : cSet.{4}`. -/
def cubicalS2Ty (Γ : cSet.{4}) : Γ ⟶ fibUAt.{0, 4}.Ty where
  app I := TypeCat.ofHom fun _ => ULift.up (cubicalS2.pull (CubeCat.toZero I.unop))
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    change cubicalS2.pull (CubeCat.toZero J.unop) =
      (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop
    rw [← FibFam.pull_comp]
    exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)

theorem cubicalS2Ty_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS2Ty Γ = cubicalS2Ty Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl

/-- Closed universe code `S² : Type 0` in `cubicalUHomSeq[1].Tm`. -/
def cubicalS2Code : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalUHomSeq.code (by get_elem_tactic) (cubicalS2Ty cubicalUHomSeq.nilCObj.1)

theorem cubicalS2Code_tp :
    cubicalS2Code ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU _ :=
  cubicalUHomSeq.code_tp (i := 0) (by get_elem_tactic) (cubicalS2Ty cubicalUHomSeq.nilCObj.1)

theorem cubicalS2Code_el {Γ : cSet.{4}} :
    cubicalUHomSeq.el (i := 0) (by get_elem_tactic)
      (ChosenTerminal.isTerminal.from Γ ≫ cubicalS2Code)
      ((Category.assoc _ _ _).trans
        ((congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·) cubicalS2Code_tp).trans
          ((cubicalUHomSeq.homSucc 0).comp_wkU _))) =
      cubicalS2Ty Γ := by
  rw [← cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) (ChosenTerminal.isTerminal.from Γ) cubicalS2Code cubicalS2Code_tp]
  exact (congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·)
    (cubicalUHomSeq.el_code (i := 0) (by get_elem_tactic) (cubicalS2Ty cubicalUHomSeq.nilCObj.1))).trans
    (cubicalS2Ty_comp (ChosenTerminal.isTerminal.from Γ))

/-- Constant semantic term `S².north : Γ ⟶ cubicalUHomSeq[0].Tm`. -/
def cubicalS2NorthTm (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun _ =>
    ULift.up ⟨cubicalS2.pull (CubeCat.toZero I.unop), cubicalS2North⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS2.pull (CubeCat.toZero J.unop) =
        (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS2.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS2North)
    dsimp only [cubicalS2North, cubicalS2]
    rw [cubicalSuspNorth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := u₁))
            (cubicalSuspNorth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS2NorthTm_tp (Γ : cSet.{4}) :
    cubicalS2NorthTm Γ ≫ cubicalUHomSeq[0].tp = cubicalS2Ty Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

theorem cubicalS2NorthTm_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS2NorthTm Γ = cubicalS2NorthTm Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl

/-- Constant semantic term `S².south : Γ ⟶ cubicalUHomSeq[0].Tm`. -/
def cubicalS2SouthTm (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun _ =>
    ULift.up ⟨cubicalS2.pull (CubeCat.toZero I.unop), cubicalS2South⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS2.pull (CubeCat.toZero J.unop) =
        (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS2.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS2South)
    dsimp only [cubicalS2South, cubicalS2]
    rw [cubicalSuspSouth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := u₁))
            (cubicalSuspSouth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS2SouthTm_tp (Γ : cSet.{4}) :
    cubicalS2SouthTm Γ ≫ cubicalUHomSeq[0].tp = cubicalS2Ty Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

theorem cubicalS2SouthTm_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS2SouthTm Γ = cubicalS2SouthTm Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro δ; rfl

/-- Closed semantic witnesses for `S².north` and `S².south`. -/
def cubicalS2NorthWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS2NorthTm cubicalUHomSeq.nilCObj.1

theorem cubicalS2NorthWitness_tp :
    cubicalS2NorthWitness ≫ cubicalUHomSeq[0].tp = cubicalS2Ty cubicalUHomSeq.nilCObj.1 :=
  cubicalS2NorthTm_tp _

def cubicalS2SouthWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS2SouthTm cubicalUHomSeq.nilCObj.1

theorem cubicalS2SouthWitness_tp :
    cubicalS2SouthWitness ≫ cubicalUHomSeq[0].tp = cubicalS2Ty cubicalUHomSeq.nilCObj.1 :=
  cubicalS2SouthTm_tp _

/-- The meridian of `cubicalS2.pull (CubeCat.toZero I)` as a `SwanIdElem` over `𝟙 I`. -/
def cubicalS2MeridSwanAt (I : CubeCat) (x : cubicalS1.fam.fiber (CubeCat.toZero I)) :
    SwanIdElem (cubicalS2.pull (CubeCat.toZero I)).fam cubicalS2North cubicalS2South (𝟙 I) :=
  ⟨(⟨cubicalSuspMerid (A := cubicalS1.fam) (f := (CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.toZero I)
      (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _))
        (cubicalS1.fam.restr (CubeCat.wk I) (CubeCat.toZero I) x))
      (CubeCat.snd I CubeCat.one 0),
    ⟨by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS2, cubicalS2North]
      rw [cubicalSuspMerid_restr]
      have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
      rw [h0, cubicalSuspMerid_bot, cubicalSuspNorth_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := u₁))
              (cubicalSuspNorth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _),
    by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS2, cubicalS2South]
      rw [cubicalSuspMerid_restr]
      have h1 : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
      rw [h1, cubicalSuspMerid_top, cubicalSuspSouth_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := u₁))
              (cubicalSuspSouth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩,
    Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

/-- Meridian body `S².merid x : Identity S² S².north S².south` over `Γ.ext (cubicalS1Ty Γ)`. -/
def cubicalS2MeridBody (Γ : cSet.{4}) :
    cubicalUHomSeq[0].ext (cubicalS1Ty.{4} Γ) ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun p =>
    let x : cubicalS1.fam.fiber (CubeCat.toZero I.unop) :=
      cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) p.2
    ULift.up ⟨fibSwanIdFam (cubicalS2.pull (CubeCat.toZero I.unop)) cubicalS2North cubicalS2South,
      cubicalS2MeridSwanAt I.unop x⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro p
    apply congrArg ULift.up
    let ΓS1 := cubicalUHomSeq[0].ext (cubicalS1Ty.{4} Γ)
    have hty : ((fibUAtId (cubicalS2NorthTm ΓS1) (cubicalS2SouthTm ΓS1)
          (cubicalS2NorthTm_tp ΓS1) (cubicalS2SouthTm_tp ΓS1)).app J (ΓS1.map f p)).down =
        ((fibUAtId (cubicalS2NorthTm ΓS1) (cubicalS2SouthTm ΓS1)
          (cubicalS2NorthTm_tp ΓS1) (cubicalS2SouthTm_tp ΓS1)).app I p).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom
        ((fibUAtId (cubicalS2NorthTm ΓS1) (cubicalS2SouthTm ΓS1)
          (cubicalS2NorthTm_tp ΓS1) (cubicalS2SouthTm_tp ΓS1)).naturality f) p)
    refine Sigma.ext hty ?_
    have hpull_eq : cubicalS2.pull (CubeCat.toZero J.unop) =
        (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)
    have hs : ∀ (X₁ X₂ : FibFam.{0} J.unop) (_ : X₁ = X₂)
        (a₁ b₁ : X₁.fam.fiber (𝟙 J.unop)) (a₂ b₂ : X₂.fam.fiber (𝟙 J.unop))
        (_ : HEq a₁ a₂) (_ : HEq b₁ b₂)
        (s₁ : SwanIdElem X₁.fam a₁ b₁ (𝟙 J.unop)) (s₂ : SwanIdElem X₂.fam a₂ b₂ (𝟙 J.unop)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ _ _ ha hb s₁ s₂ hp hc
      cases eq_of_heq ha; cases eq_of_heq hb
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hc))
    have hn : HEq (cubicalS2North (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
        ((cubicalS2.pull (CubeCat.toZero I.unop)).fam.restr f.unop (𝟙 I.unop) cubicalS2North) := by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS2North, cubicalS2]; rw [cubicalSuspNorth_restr]
      have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := u₁))
              (cubicalSuspNorth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    have hso : HEq (cubicalS2South (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
        ((cubicalS2.pull (CubeCat.toZero I.unop)).fam.restr f.unop (𝟙 I.unop) cubicalS2South) := by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS2South, cubicalS2]; rw [cubicalSuspSouth_restr]
      have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := u₁))
              (cubicalSuspSouth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    refine hs _ _ hpull_eq _ _ _ _ hn hso _ _ ?_ rfl
    change HEq (cubicalSuspMerid (A := cubicalS1.fam) (f := (CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ CubeCat.toZero J.unop) _ (CubeCat.snd J.unop CubeCat.one 0))
      ((fibSwanIdFam (cubicalS2.pull (CubeCat.toZero I.unop)) cubicalS2North cubicalS2South).fam.restr f.unop (𝟙 I.unop)
        (cubicalS2MeridSwanAt I.unop (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) p.2))).1.1.1
    dsimp only [cubicalS2MeridSwanAt, fibSwanIdFam, pshSwanIdFam, pshPathFam,
      FibFam.pull, HSFam.pull, cubicalS2]
    rw [cubicalSuspMerid_restr]
    have hsnd : FreeDM.subst (cubeLift f.unop) (CubeCat.snd I.unop CubeCat.one 0) =
        CubeCat.snd J.unop CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk J.unop ≫ f.unop) (CubeCat.snd J.unop CubeCat.one)) 0
    rw [hsnd]
    have hx_eq : HEq (cubicalS1.fam.restr (CubeCat.wk J.unop) (CubeCat.toZero J.unop)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) (ΓS1.map f p).2))
        (cubicalS1.fam.restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ CubeCat.toZero I.unop)
          (cubicalS1.fam.restr (CubeCat.wk I.unop) (CubeCat.toZero I.unop)
            (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) p.2))) := by
      have hp2 : HEq (ΓS1.map f p).2 (cubicalS1.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2) := by
        dsimp only [ΓS1, cubicalUHomSeq, fibUAt]
        exact cast_heq _ _
      have hcast_r : ∀ (g₁ g₂ : I.unop ⟶ CubeCat.zero) (_ : g₁ = g₂) (x : cubicalS1.fam.fiber g₁),
          HEq (cubicalS1.fam.restr f.unop g₂ (cast (congrArg cubicalS1.fam.fiber ‹g₁ = g₂›) x))
              (cubicalS1.fam.restr f.unop g₁ x) := by rintro _ _ rfl _; rfl
      have h1 : HEq (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero J.unop))) (ΓS1.map f p).2)
          (cubicalS1.fam.restr f.unop (CubeCat.toZero I.unop)
            (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero I.unop))) p.2)) :=
        (cast_heq (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero J.unop))) (ΓS1.map f p).2).trans
          (hp2.trans (hcast_r _ _ (cubeCat_toZero_eq _ (CubeCat.toZero I.unop)) p.2).symm)
      have h2 : HEq (cubicalS1.fam.restr (CubeCat.wk J.unop) (CubeCat.toZero J.unop)
            (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) (ΓS1.map f p).2))
          (cubicalS1.fam.restr (CubeCat.wk J.unop) (f.unop ≫ CubeCat.toZero I.unop)
            (cubicalS1.fam.restr f.unop (CubeCat.toZero I.unop)
              (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) p.2))) := by
        have hc : ∀ (g₁ g₂ : J.unop ⟶ CubeCat.zero) (_ : g₁ = g₂)
            (a₁ : cubicalS1.fam.fiber g₁) (a₂ : cubicalS1.fam.fiber g₂) (_ : HEq a₁ a₂),
            HEq (cubicalS1.fam.restr (CubeCat.wk J.unop) g₁ a₁)
                (cubicalS1.fam.restr (CubeCat.wk J.unop) g₂ a₂) := by
          rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _) _ _ h1
      refine h2.trans ?_
      rw [← cubicalS1.fam.restr_comp, ← cubicalS1.fam.restr_comp]
      have hwk : CubeCat.wk J.unop ≫ f.unop = cubeLift f.unop ≫ CubeCat.wk I.unop := (cubeLift_wk f.unop).symm
      exact cubicalS1.fam.restr_heq_of_eq hwk (CubeCat.toZero I.unop) _
    have hm : ∀ (u₁ u₂ : CubeCat.prod J.unop CubeCat.one ⟶ CubeCat.zero) (_ : u₁ = u₂)
        (a₁ : cubicalS1.fam.fiber (CubeCat.toZero (CubeCat.prod J.unop CubeCat.one)))
        (a₂ : cubicalS1.fam.fiber (CubeCat.toZero (CubeCat.prod J.unop CubeCat.one))) (_ : a₁ = a₂),
        HEq (cubicalSuspMerid (A := cubicalS1.fam) (f := u₁) a₁ (CubeCat.snd J.unop CubeCat.one 0))
            (cubicalSuspMerid (A := cubicalS1.fam) (f := u₂) a₂ (CubeCat.snd J.unop CubeCat.one 0)) := by
      rintro _ _ rfl _ _ rfl; rfl
    have ha_eq : cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod J.unop CubeCat.one))))
        (cubicalS1.fam.restr (CubeCat.wk J.unop) (CubeCat.toZero J.unop)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero J.unop))) (ΓS1.map f p).2)) =
        cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod J.unop CubeCat.one))))
          (cubicalS1.fam.restr (cubeLift f.unop) (CubeCat.toZero (CubeCat.prod I.unop CubeCat.one))
            (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod I.unop CubeCat.one))))
              (cubicalS1.fam.restr (CubeCat.wk I.unop) (CubeCat.toZero I.unop)
                (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ (CubeCat.toZero I.unop))) p.2)))) := by
      have hcast_r2 : ∀ (g₁ g₂ : CubeCat.prod I.unop CubeCat.one ⟶ CubeCat.zero) (_ : g₁ = g₂)
          (x : cubicalS1.fam.fiber g₁),
          HEq (cubicalS1.fam.restr (cubeLift f.unop) g₂ (cast (congrArg cubicalS1.fam.fiber ‹g₁ = g₂›) x))
              (cubicalS1.fam.restr (cubeLift f.unop) g₁ x) := by rintro _ _ rfl _; rfl
      exact eq_of_heq ((cast_heq _ _).trans (hx_eq.trans ((hcast_r2 _ _ (cubeCat_toZero_eq _ _) _).symm.trans (cast_heq _ _).symm)))
    exact (hm _ _ (cubeCat_toZero_eq _ _) _ _ ha_eq).trans (cast_heq _ _).symm

theorem cubicalS2MeridBody_tp (Γ : cSet.{4}) :
    cubicalS2MeridBody Γ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0).Id
        (cubicalS2NorthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} Γ)))
        (cubicalS2SouthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} Γ)))
        (cubicalS2NorthTm_tp _) (cubicalS2SouthTm_tp _) := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro p
  apply congrArg ULift.up; rfl

/-- Closed semantic witness for `S².merid : S¹ → Identity S² S².north S².south`. -/
def cubicalS2MeridWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0).lam _ (cubicalS2MeridBody cubicalUHomSeq.nilCObj.1)
    (cubicalS2MeridBody_tp _)

theorem cubicalS2MeridWitness_tp :
    cubicalS2MeridWitness ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0).Pi
        ((cubicalUHomSeq.idIntro 0).Id
          (cubicalS2NorthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)))
          (cubicalS2SouthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)))
          (cubicalS2NorthTm_tp _) (cubicalS2SouthTm_tp _)) :=
  (cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _

/-! ## 2. Universe-Polymorphic Semantic `cubicalS1RecTerm` & Strict `base` β-Rule -/

section S1RecTerm

universe v

/-- Universe-polymorphic semantic eliminator out of `cubicalS1Ty Γ` into ANY target family
    `B : Γ ⟶ fibUAt.{v, max (v + 1) 4}.Ty` equipped with `b : B` and Swan loop `ℓ : Identity B b b`. -/
def cubicalS1RecTerm {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (b : Γ ⟶ fibUAt.{v, 4}.Tm) (hb : b ≫ fibUAt.{v, 4}.tp = B)
    (ℓ : Γ ⟶ fibUAt.{v, 4}.Tm) (hℓ : ℓ ≫ fibUAt.{v, 4}.tp = fibUAtId b b hb hb) :
    fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm where
  app I := TypeCat.ofHom fun p =>
    let Bγ := (B.app I p.1).down
    let bγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hb I) p.1)))
        (b.app I p.1).down.2
    let ℓsw : SwanIdElem Bγ.fam bγ bγ (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ I) p.1)))
        (ℓ.app I p.1).down.2
    ULift.up ⟨Bγ, cubicalS1Rec Bγ bγ (swanToPath ℓsw) (𝟙 I.unop) p.2⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro p
    apply congrArg ULift.up
    have hB : (B.app J (Γ.map f p.1)).down = (B.app I p.1).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality f) p.1)
    refine Sigma.ext hB ?_
    let Bγ := (B.app I p.1).down
    let Bγ' := (B.app J (Γ.map f p.1)).down
    let bγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hb I) p.1)))
        (b.app I p.1).down.2
    let bγ' : Bγ'.fam.fiber (𝟙 J.unop) :=
      cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hb J) (Γ.map f p.1))))
        (b.app J (Γ.map f p.1)).down.2
    let ℓsw : SwanIdElem Bγ.fam bγ bγ (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{v} I.unop => X.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ I) p.1)))
        (ℓ.app I p.1).down.2
    let ℓsw' : SwanIdElem Bγ'.fam bγ' bγ' (𝟙 J.unop) :=
      cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ J) (Γ.map f p.1))))
        (ℓ.app J (Γ.map f p.1)).down.2
    have hb_eq : HEq bγ' (Bγ.fam.restr f.unop (𝟙 I.unop) bγ) := by
      have hsnd : ∀ {q₁ q₂ : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, q₁ = q₂ → HEq q₁.2 q₂.2 := by
        rintro _ _ rfl; rfl
      have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (b.naturality f) p.1)
      have htpI : (b.app I p.1).down.1 = Bγ :=
        show ((b ≫ fibUAt.{v, 4}.tp).app I p.1).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hb I) p.1)
      have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
              (X₂.fam.restr f.unop (𝟙 I.unop)
                (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
        rintro _ _ rfl _; rfl
      exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (b.app I p.1).down.2))
    have hℓ_eq : HEq (swanToPath ℓsw').1 (Bγ.fam.restr (cubeLift f.unop) (CubeCat.wk I.unop) (swanToPath ℓsw).1) := by
      have hsnd : ∀ {q₁ q₂ : Σ X : FibFam.{v} J.unop, X.fam.fiber (𝟙 J.unop)}, q₁ = q₂ → HEq q₁.2 q₂.2 := by
        rintro _ _ rfl; rfl
      have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (ℓ.naturality f) p.1)
      have htpI : (ℓ.app I p.1).down.1 = fibSwanIdFam Bγ bγ bγ :=
        show ((ℓ ≫ fibUAt.{v, 4}.tp).app I p.1).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ I) p.1)
      have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (x : X₁.fam.fiber (𝟙 I.unop)),
          HEq (X₁.fam.restr f.unop (𝟙 I.unop) x)
              (X₂.fam.restr f.unop (𝟙 I.unop)
                (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) x)) := by
        rintro _ _ rfl _; rfl
      have hsw_nat : HEq ℓsw' ((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw) :=
        (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI (ℓ.app I p.1).down.2))
      have hfst : ∀ (X₁ X₂ : FibFam.{v} J.unop) (_ : X₁ = X₂)
          (a₁ c₁ : X₁.fam.fiber (𝟙 J.unop)) (a₂ c₂ : X₂.fam.fiber (𝟙 J.unop))
          (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
          (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 J.unop)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 J.unop)),
          HEq s₁ s₂ → HEq (swanToPath s₁).1 (swanToPath s₂).1 := by
        rintro _ _ rfl _ _ _ _ ha hc _ _ hs; cases eq_of_heq ha; cases eq_of_heq hc; cases eq_of_heq hs; rfl
      have hsw_cast : HEq ℓsw'
          (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop)) (fibSwanIdFam_pull f.unop Bγ bγ bγ))
            ((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw)) :=
        hsw_nat.trans (cast_heq _ _).symm
      refine (hfst Bγ' (Bγ.pull f.unop) hB _ _ _ _ hb_eq hb_eq ℓsw' _ hsw_cast).trans ?_
      have hpull_heq := ((swanIdElem_pull_heq_iff f.unop Bγ.fam bγ bγ (𝟙 J.unop)
        ((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw)
        (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop)) (fibSwanIdFam_pull f.unop Bγ bγ bγ))
          ((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw))).mp (cast_heq _ _).symm).1
      have hp1 : HEq (swanToPath (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop)) (fibSwanIdFam_pull f.unop Bγ bγ bγ))
          ((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw))).1
        (((fibSwanIdFam Bγ bγ bγ).fam.restr f.unop (𝟙 I.unop) ℓsw).1.1.1) := by
        have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
            (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
            (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
          rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
          have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
          subst hp; cases eq_of_heq hxy; rfl
        refine hsub (congrArg Bγ.fam.fiber (by simp only [Category.comp_id])) ?_ _ _ hpull_heq.symm
        intro a b hab
        have hr0 : HEq (Bγ.fam.restr (CubeCat.face0 J.unop) ((CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ f.unop) a)
            (Bγ.fam.restr (CubeCat.face0 J.unop) (CubeCat.wk J.unop ≫ f.unop ≫ 𝟙 I.unop) b) := by
          have hc : ∀ (g₁ g₂ : CubeCat.prod J.unop CubeCat.one ⟶ I.unop) (_ : g₁ = g₂)
              (u₁ : Bγ.fam.fiber g₁) (u₂ : Bγ.fam.fiber g₂) (_ : HEq u₁ u₂),
              HEq (Bγ.fam.restr (CubeCat.face0 J.unop) g₁ u₁) (Bγ.fam.restr (CubeCat.face0 J.unop) g₂ u₂) := by
            rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
          exact hc _ _ (by simp only [Category.comp_id]) _ _ hab
        have hr1 : HEq (Bγ.fam.restr (CubeCat.face1 J.unop) ((CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ f.unop) a)
            (Bγ.fam.restr (CubeCat.face1 J.unop) (CubeCat.wk J.unop ≫ f.unop ≫ 𝟙 I.unop) b) := by
          have hc : ∀ (g₁ g₂ : CubeCat.prod J.unop CubeCat.one ⟶ I.unop) (_ : g₁ = g₂)
              (u₁ : Bγ.fam.fiber g₁) (u₂ : Bγ.fam.fiber g₂) (_ : HEq u₁ u₂),
              HEq (Bγ.fam.restr (CubeCat.face1 J.unop) g₁ u₁) (Bγ.fam.restr (CubeCat.face1 J.unop) g₂ u₂) := by
            rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
          exact hc _ _ (by simp only [Category.comp_id]) _ _ hab
        have hb0 : HEq (Bγ.fam.restr (𝟙 J.unop) (𝟙 J.unop ≫ f.unop) (Bγ.fam.restr f.unop (𝟙 I.unop) bγ))
            (Bγ.fam.restr (f.unop ≫ 𝟙 I.unop) (𝟙 I.unop) bγ) := by
          have hc : ∀ (g₁ g₂ : J.unop ⟶ I.unop) (_ : g₁ = g₂)
              (u₁ : Bγ.fam.fiber g₁) (u₂ : Bγ.fam.fiber g₂) (_ : HEq u₁ u₂),
              HEq (Bγ.fam.restr (𝟙 J.unop) g₁ u₁) (Bγ.fam.restr (𝟙 J.unop) g₂ u₂) := by
            rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
          have h1 := hc (𝟙 J.unop ≫ f.unop) (f.unop ≫ 𝟙 I.unop) (by rw [Category.id_comp, Category.comp_id])
            (Bγ.fam.restr f.unop (𝟙 I.unop) bγ) (Bγ.fam.restr f.unop (𝟙 I.unop) bγ) HEq.rfl
          exact h1.trans (heq_of_eq (Bγ.fam.restr_id (f.unop ≫ 𝟙 I.unop) (Bγ.fam.restr f.unop (𝟙 I.unop) bγ)))
        constructor
        · rintro ⟨h0, h1⟩; exact ⟨hr0.symm.trans (h0.trans hb0), hr1.symm.trans (h1.trans hb0)⟩
        · rintro ⟨h0, h1⟩; exact ⟨hr0.trans (h0.trans hb0.symm), hr1.trans (h1.trans hb0.symm)⟩
      refine hp1.trans ?_
      dsimp only [fibSwanIdFam, pshSwanIdFam, pshPathFam, swanToPath]
      have hwk_eq : CubeCat.wk I.unop ≫ 𝟙 I.unop = CubeCat.wk I.unop := Category.comp_id _
      have hc : ∀ (g₁ g₂ : CubeCat.prod I.unop CubeCat.one ⟶ I.unop) (_ : g₁ = g₂)
          (u₁ : Bγ.fam.fiber g₁) (u₂ : Bγ.fam.fiber g₂) (_ : HEq u₁ u₂),
          HEq (Bγ.fam.restr (cubeLift f.unop) g₁ u₁) (Bγ.fam.restr (cubeLift f.unop) g₂ u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact (cast_heq _ _).trans (hc _ _ hwk_eq _ _ HEq.rfl)
    have hnat_rec : Bγ.fam.restr f.unop (𝟙 I.unop) (cubicalS1Rec Bγ bγ (swanToPath ℓsw) (𝟙 I.unop) p.2) =
        cubicalS1Rec Bγ bγ (swanToPath ℓsw) (f.unop ≫ 𝟙 I.unop)
          (cubicalS1.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2) :=
      cubicalS1Rec_restr Bγ bγ (swanToPath ℓsw) f.unop (𝟙 I.unop) p.2
    have hcongr : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
        (b₁ : Y₁.fam.fiber (𝟙 J.unop)) (b₂ : Y₂.fam.fiber (𝟙 J.unop)) (_ : HEq b₁ b₂)
        (p₁ : (pshPathFam Y₁.fam b₁ b₁).fiber (𝟙 J.unop))
        (p₂ : (pshPathFam Y₂.fam b₂ b₂).fiber (𝟙 J.unop)) (_ : HEq p₁.1 p₂.1)
        (x₁ : cubicalS1.fam.fiber (𝟙 J.unop ≫ CubeCat.toZero J.unop)),
        HEq (cubicalS1Rec Y₁ b₁ p₁ (𝟙 J.unop) x₁) (cubicalS1Rec Y₂ b₂ p₂ (𝟙 J.unop) x₁) := by
      rintro _ _ rfl _ _ hb' p₁ p₂ hp' _; cases eq_of_heq hb'
      have hp_eq : p₁ = p₂ := Subtype.ext (eq_of_heq hp'); subst hp_eq; rfl
    have hpull_rec : cubicalS1Rec (Bγ.pull f.unop)
        (cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop)) hB) bγ')
        (cast (congrArg (fun X : FibFam.{v} J.unop =>
          ∀ (b₀ : X.fam.fiber (𝟙 J.unop)), HEq b₀ bγ' → (pshPathFam X.fam b₀ b₀).fiber (𝟙 J.unop)) hB)
          (fun b₀ hb₀ => by cases eq_of_heq hb₀; exact swanToPath ℓsw')
          (cast (congrArg (fun X : FibFam.{v} J.unop => X.fam.fiber (𝟙 J.unop)) hB) bγ') (cast_heq _ _))
        (𝟙 J.unop) ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map f p).2 =
        cubicalS1Rec Bγ bγ (swanToPath ℓsw) (𝟙 J.unop ≫ f.unop)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _))
            ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map f p).2) := by
      refine cubicalS1Rec_pull f.unop Bγ bγ (swanToPath ℓsw) _ _
        ((cast_heq _ _).trans hb_eq) ?_ (𝟙 J.unop) _
      have hcast_p : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (hY : Y₁ = Y₂)
          (b₁ : Y₁.fam.fiber (𝟙 J.unop)) (b₂ : Y₂.fam.fiber (𝟙 J.unop)) (hb' : HEq b₁ b₂)
          (q : (pshPathFam Y₁.fam b₁ b₁).fiber (𝟙 J.unop)),
          HEq (cast (congrArg (fun X : FibFam.{v} J.unop =>
            ∀ (b₀ : X.fam.fiber (𝟙 J.unop)), HEq b₀ b₁ → (pshPathFam X.fam b₀ b₀).fiber (𝟙 J.unop)) hY)
            (fun b₀ hb₀ => by cases eq_of_heq hb₀; exact q) b₂ hb'.symm).1 q.1 := by
        rintro _ _ rfl _ _ hb' _; cases eq_of_heq hb'; rfl
      refine (hcast_p Bγ' (Bγ.pull f.unop) hB bγ' _ (cast_heq _ _).symm (swanToPath ℓsw')).trans ?_
      refine hℓ_eq.trans ?_
      have hwk_eq : CubeCat.wk I.unop = CubeCat.wk I.unop ≫ 𝟙 I.unop := (Category.comp_id _).symm
      have hc : ∀ (g₁ g₂ : CubeCat.prod I.unop CubeCat.one ⟶ I.unop) (_ : g₁ = g₂)
          (u₁ : Bγ.fam.fiber g₁) (u₂ : Bγ.fam.fiber g₂) (_ : HEq u₁ u₂),
          HEq (Bγ.fam.restr (cubeLift f.unop) g₁ u₁) (Bγ.fam.restr (cubeLift f.unop) g₂ u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact hc _ _ hwk_eq _ _ HEq.rfl
    have h1 : HEq (cubicalS1Rec Bγ' bγ' (swanToPath ℓsw') (𝟙 J.unop)
          ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map f p).2)
        (cubicalS1Rec Bγ bγ (swanToPath ℓsw) (𝟙 J.unop ≫ f.unop)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _))
            ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map f p).2)) := by
      refine (hcongr Bγ' (Bγ.pull f.unop) hB bγ' _ (cast_heq _ _).symm (swanToPath ℓsw') _ ?_ _).trans
        (heq_of_eq hpull_rec)
      have hcast_p : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (hY : Y₁ = Y₂)
          (b₁ : Y₁.fam.fiber (𝟙 J.unop)) (b₂ : Y₂.fam.fiber (𝟙 J.unop)) (hb' : HEq b₁ b₂)
          (q : (pshPathFam Y₁.fam b₁ b₁).fiber (𝟙 J.unop)),
          HEq q.1 (cast (congrArg (fun X : FibFam.{v} J.unop =>
            ∀ (b₀ : X.fam.fiber (𝟙 J.unop)), HEq b₀ b₁ → (pshPathFam X.fam b₀ b₀).fiber (𝟙 J.unop)) hY)
            (fun b₀ hb₀ => by cases eq_of_heq hb₀; exact q) b₂ hb'.symm).1 := by
        rintro _ _ rfl _ _ hb' _; cases eq_of_heq hb'; rfl
      exact hcast_p Bγ' (Bγ.pull f.unop) hB bγ' _ (cast_heq _ _).symm (swanToPath ℓsw')
    refine h1.trans ?_
    refine (?_ : HEq _ _).trans (heq_of_eq hnat_rec.symm)
    have hrec_eq : ∀ (g₁ g₂ : J.unop ⟶ I.unop) (_ : g₁ = g₂)
        (x₁ : cubicalS1.fam.fiber (g₁ ≫ CubeCat.toZero I.unop))
        (x₂ : cubicalS1.fam.fiber (g₂ ≫ CubeCat.toZero I.unop)) (_ : HEq x₁ x₂),
        HEq (cubicalS1Rec Bγ bγ (swanToPath ℓsw) g₁ x₁) (cubicalS1Rec Bγ bγ (swanToPath ℓsw) g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hrec_eq (𝟙 J.unop ≫ f.unop) (f.unop ≫ 𝟙 I.unop)
      (by rw [Category.id_comp, Category.comp_id]) _ _
      ((cast_heq _ _).trans (cast_heq _ _))

theorem cubicalS1RecTerm_tp {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (b : Γ ⟶ fibUAt.{v, 4}.Tm) (hb : b ≫ fibUAt.{v, 4}.tp = B)
    (ℓ : Γ ⟶ fibUAt.{v, 4}.Tm) (hℓ : ℓ ≫ fibUAt.{v, 4}.tp = fibUAtId b b hb hb) :
    cubicalS1RecTerm B b hb ℓ hℓ ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ B := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro p
  apply ULift.ext; rfl

/-- **Strict `base` β-rule** for `cubicalS1RecTerm`: evaluating at `S¹.base` equals `b` on the nose! -/
theorem cubicalS1RecTerm_base {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (b : Γ ⟶ fibUAt.{v, 4}.Tm) (hb : b ≫ fibUAt.{v, 4}.tp = B)
    (ℓ : Γ ⟶ fibUAt.{v, 4}.Tm) (hℓ : ℓ ≫ fibUAt.{v, 4}.tp = fibUAtId b b hb hb) :
    fibUAt.{0, max (v + 1) 4}.sec (cubicalS1Ty.{max (v + 1) 4} Γ)
        (cubicalS1BaseTm.{max (v + 1) 4} Γ) (cubicalS1BaseTm_tp.{max (v + 1) 4} Γ) ≫
        cubicalS1RecTerm B b hb ℓ hℓ = b := by
  let s := fibUAt.{0, max (v + 1) 4}.sec (cubicalS1Ty.{max (v + 1) 4} Γ)
    (cubicalS1BaseTm.{max (v + 1) 4} Γ) (cubicalS1BaseTm_tp.{max (v + 1) 4} Γ)
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  apply congrArg ULift.up
  have hfst : (s.app I γ).1 = γ :=
    show ((s ≫ fibUAt.{0, max (v + 1) 4}.disp _).app I γ) = (NatTrans.app (𝟙 Γ) I γ) from
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibUAt.{0, max (v + 1) 4}.sec_disp (cubicalS1Ty.{max (v + 1) 4} Γ)
          (cubicalS1BaseTm.{max (v + 1) 4} Γ) (cubicalS1BaseTm_tp.{max (v + 1) 4} Γ)) I) γ
  have hsnd : (s.app I γ).2 = cubicalS1Base := by
    have hvar : ((s ≫ fibUAt.{0, max (v + 1) 4}.var (cubicalS1Ty.{max (v + 1) 4} Γ)).app I γ).down =
        ((cubicalS1BaseTm.{max (v + 1) 4} Γ).app I γ).down :=
      congrArg ULift.down
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (fibUAt.{0, max (v + 1) 4}.sec_var (cubicalS1Ty.{max (v + 1) 4} Γ)
            (cubicalS1BaseTm.{max (v + 1) 4} Γ) (cubicalS1BaseTm_tp.{max (v + 1) 4} Γ)) I) γ)
    have h2 : ∀ {p q : Σ X : FibFam.{0} I.unop, X.fam.fiber (𝟙 I.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    exact eq_of_heq (h2 hvar)
  have hstep : ∀ (q : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).obj I),
      q.1 = γ → q.2 = cubicalS1Base →
      ((cubicalS1RecTerm B b hb ℓ hℓ).app I q).down = (b.app I γ).down := by
    rintro ⟨γ', x'⟩ rfl rfl
    change (⟨(B.app I γ').down,
      cubicalS1Rec (B.app I γ').down _ _ (𝟙 I.unop) cubicalS1Base⟩ :
        Σ X : FibFam.{v} I.unop, X.fam.fiber (𝟙 I.unop)) = (b.app I γ').down
    rw [cubicalS1Rec_base]
    have htp : (B.app I γ').down = (b.app I γ').down.1 :=
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hb I) γ')).symm
    exact Sigma.ext htp (cast_heq _ _)
  exact hstep (s.app I γ) hfst hsnd

end S1RecTerm

end

end Cubical
