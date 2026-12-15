module

public import HoTTLean.Cubical.CubicalCircleBridge

/-!
# Closed Eliminator Witnesses & `Interpretation.ofType` Bridges for Cubical `S¹` & `S²`

Builds the closed `cubicalUHomSeq` witnesses for `S1.rec₀`, `S1.rec₀_base`, `S1.rec₁`,
`S1.rec₁_base`, together with `Interpretation.ofType` bridges for the cubical HIT axioms
(`S1`, `S1.base`, `S1.loop`, `S1.rec₀`, `S1.rec₀_base`, `S1.rec₁`, `S1.rec₁_base`,
`S2`, `S2.north`, `S2.south`, `S2.merid`) in `Cubical.cubicalUHomSeq`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. Syntactic Expressions for the Cubical HIT Axioms -/

def cubicalS1Expr (χ : Type*) : SynthLean.Expr χ := .univ 0

def cubicalS1BaseExpr {χ : Type*} (cS1 : χ) : SynthLean.Expr χ :=
  .el (.ax cS1 (.univ 0))

def cubicalS1LoopExpr {χ : Type*} (cS1 cBase : χ) : SynthLean.Expr χ :=
  .Id (.el (.ax cS1 (.univ 0)))
    (.ax cBase (.el (.ax cS1 (.univ 0))))
    (.ax cBase (.el (.ax cS1 (.univ 0))))

def cubicalS1RecExpr {χ : Type*} (v : Nat) (cS1 : χ) : SynthLean.Expr χ :=
  .pi (v + 1) v (.univ v)
    (.pi v v (.el (.bvar 0))
      (.pi v v (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.pi 0 v (.el (.ax cS1 (.univ 0))) (.el (.bvar 3)))))

def cubicalS1RecBaseExpr {χ : Type*} (v : Nat) (cS1 cBase cRec : χ) : SynthLean.Expr χ :=
  let s1Ty : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let baseTm : SynthLean.Expr χ := .ax cBase s1Ty
  let recTy : SynthLean.Expr χ := cubicalS1RecExpr v cS1
  .pi (v + 1) v (.univ v)
    (.pi v v (.el (.bvar 0))
      (.pi v v (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.Id (.el (.bvar 2))
          (.app 0 (.el (.bvar 3))
            (.app v (.pi 0 v s1Ty (.el (.bvar 3)))
              (.app v (.pi v v (.Id (.el (.bvar 2)) (.bvar 0) (.bvar 0))
                  (.pi 0 v s1Ty (.el (.bvar 3))))
                (.app (v + 1)
                  (.pi v v (.el (.bvar 0))
                    (.pi v v (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
                      (.pi 0 v s1Ty (.el (.bvar 3)))))
                  (.ax cRec recTy) (.bvar 2))
                (.bvar 1))
              (.bvar 0))
            baseTm)
          (.bvar 1))))

def cubicalS2Expr (χ : Type*) : SynthLean.Expr χ := .univ 0

def cubicalS2PoleExpr {χ : Type*} (cS2 : χ) : SynthLean.Expr χ :=
  .el (.ax cS2 (.univ 0))

def cubicalS2MeridExpr {χ : Type*} (cS1 cS2 cNorth cSouth : χ) : SynthLean.Expr χ :=
  let s2Ty : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
  .pi 0 0 (.el (.ax cS1 (.univ 0)))
    (.Id s2Ty (.ax cNorth s2Ty) (.ax cSouth s2Ty))

/-! ## 2. Closed Witnesses for `S¹.rec₀`, `S¹.rec₀_base`, `S¹.rec₁`, `S¹.rec₁_base` -/

namespace CubicalS1RecCtx

abbrev Γ₀ : cubicalUHomSeq.CObj := cubicalUHomSeq.nilCObj

/-! ### Level `v = 0` (`B : Type 0`) -/

abbrev U₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU _
abbrev Γ₁₀ : cubicalUHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) U₀
abbrev vB₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var U₀
theorem vB₁₀_tp : vB₁₀ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU _ :=
  (cubicalUHomSeq[1].var_tp U₀).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)
abbrev B₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (by get_elem_tactic) vB₁₀ vB₁₀_tp

abbrev Γ₂₀ : cubicalUHomSeq.CObj := Γ₁₀.snoc (by get_elem_tactic) B₁₀
abbrev d₂₀ : Γ₂₀.1 ⟶ Γ₁₀.1 := cubicalUHomSeq[0].disp B₁₀
abbrev B₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := d₂₀ ≫ B₁₀
abbrev b₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var B₁₀
theorem b₂₀_tp : b₂₀ ≫ cubicalUHomSeq[0].tp = B₂₀ := cubicalUHomSeq[0].var_tp B₁₀
abbrev Id₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.idIntro 0).Id b₂₀ b₂₀ b₂₀_tp b₂₀_tp

abbrev Γ₃₀ : cubicalUHomSeq.CObj := Γ₂₀.snoc (by get_elem_tactic) Id₂₀
abbrev d₃₀ : Γ₃₀.1 ⟶ Γ₂₀.1 := cubicalUHomSeq[0].disp Id₂₀
abbrev B₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := d₃₀ ≫ B₂₀
abbrev b₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm := d₃₀ ≫ b₂₀
theorem b₃₀_tp : b₃₀ ≫ cubicalUHomSeq[0].tp = B₃₀ :=
  (Category.assoc _ _ _).trans (congrArg (d₃₀ ≫ ·) b₂₀_tp)
abbrev ℓ₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var Id₂₀
theorem ℓ₃₀_tp : ℓ₃₀ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.idIntro 0).Id b₃₀ b₃₀ b₃₀_tp b₃₀_tp :=
  (cubicalUHomSeq[0].var_tp Id₂₀).trans ((cubicalUHomSeq.idIntro 0).Id_comp d₃₀ b₂₀ b₂₀ b₂₀_tp b₂₀_tp)

abbrev S1_₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₃₀.1
abbrev Γ₃₀S1 : cubicalUHomSeq.CObj := Γ₃₀.snoc (by get_elem_tactic) S1_₃₀
abbrev B₃₀S1 : Γ₃₀S1.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].disp S1_₃₀ ≫ B₃₀
abbrev PiS1_₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi B₃₀S1

abbrev T₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi PiS1_₃₀
abbrev T₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi T₂₀
abbrev T₀₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0).Pi T₁₀

/-- Closed semantic witness for `S1.rec₀ : (B : Type 0) → (b : B) → Identity B b b → S1 → B`. -/
def rec₀Witness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let body : Γ₃₀S1.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1RecTerm.{0} B₃₀ b₃₀ b₃₀_tp ℓ₃₀ ℓ₃₀_tp
  have hbody : body ≫ cubicalUHomSeq[0].tp = B₃₀S1 := cubicalS1RecTerm_tp.{0} B₃₀ b₃₀ b₃₀_tp ℓ₃₀ ℓ₃₀_tp
  let f₃ := (cubicalUHomSeq.polyPi 0 0).lam B₃₀S1 body hbody
  let f₂ := (cubicalUHomSeq.polyPi 0 0).lam PiS1_₃₀ f₃ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)
  let f₁ := (cubicalUHomSeq.polyPi 0 0).lam T₂₀ f₂ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 1 0).lam T₁₀ f₁ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)

theorem rec₀Witness_tp : rec₀Witness ≫ cubicalUHomSeq[1].tp = T₀₀ :=
  (cubicalUHomSeq.polyPi 1 0).lam_tp _ _ _

/-- Evaluated `S1.rec₀ B b ℓ S1.base` over `Γ₃₀` equals `b₃₀` strictly on the nose! -/
def rec₀AppliedAtBase : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm :=
  let body : Γ₃₀S1.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1RecTerm.{0} B₃₀ b₃₀ b₃₀_tp ℓ₃₀ ℓ₃₀_tp
  have hbody : body ≫ cubicalUHomSeq[0].tp = B₃₀S1 := cubicalS1RecTerm_tp.{0} B₃₀ b₃₀ b₃₀_tp ℓ₃₀ ℓ₃₀_tp
  let f₃ := (cubicalUHomSeq.polyPi 0 0).lam B₃₀S1 body hbody
  (cubicalUHomSeq.polyPi 0 0).app B₃₀S1 f₃ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)
    (cubicalS1BaseTm.{4} Γ₃₀.1) (cubicalS1BaseTm_tp.{4} Γ₃₀.1)

theorem rec₀AppliedAtBase_eq : rec₀AppliedAtBase = b₃₀ := by
  dsimp only [rec₀AppliedAtBase]
  rw [(cubicalUHomSeq.polyPi 0 0).app_lam]
  exact cubicalS1RecTerm_base.{0} B₃₀ b₃₀ b₃₀_tp ℓ₃₀ ℓ₃₀_tp

theorem rec₀AppliedAtBase_tp : rec₀AppliedAtBase ≫ cubicalUHomSeq[0].tp = B₃₀ := by
  rw [rec₀AppliedAtBase_eq]; exact b₃₀_tp

abbrev BaseId₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0).Id rec₀AppliedAtBase b₃₀ rec₀AppliedAtBase_tp b₃₀_tp
abbrev BaseT₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi BaseId₃₀
abbrev BaseT₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi BaseT₂₀
abbrev BaseT₀₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0).Pi BaseT₁₀

/-- Closed semantic witness for `S1.rec₀_base` — literally `refl` via `rec₀AppliedAtBase_eq`! -/
def rec₀BaseWitness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let r₃ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.idIntro 0).refl b₃₀ b₃₀_tp
  have hr₃ : r₃ ≫ cubicalUHomSeq[0].tp = BaseId₃₀ := by
    refine ((cubicalUHomSeq.idIntro 0).refl_tp b₃₀ b₃₀_tp).trans ?_
    have hcongr : ∀ (u₁ u₂ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = B₃₀) (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = B₃₀),
        (cubicalUHomSeq.idIntro 0).Id u₁ b₃₀ hu₁ b₃₀_tp = (cubicalUHomSeq.idIntro 0).Id u₂ b₃₀ hu₂ b₃₀_tp := by
      rintro _ _ rfl _ _; rfl
    exact hcongr b₃₀ rec₀AppliedAtBase rec₀AppliedAtBase_eq.symm b₃₀_tp rec₀AppliedAtBase_tp
  let r₂ := (cubicalUHomSeq.polyPi 0 0).lam BaseId₃₀ r₃ hr₃
  let r₁ := (cubicalUHomSeq.polyPi 0 0).lam BaseT₂₀ r₂ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 1 0).lam BaseT₁₀ r₁ ((cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _)

theorem rec₀BaseWitness_tp : rec₀BaseWitness ≫ cubicalUHomSeq[1].tp = BaseT₀₀ :=
  (cubicalUHomSeq.polyPi 1 0).lam_tp _ _ _

/-! ### Level `v = 1` (`B : Type 1`) -/

abbrev U₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.homSucc 1).wkU _
abbrev Γ₁₁ : cubicalUHomSeq.CObj := Γ₀.snoc (by get_elem_tactic) U₁
abbrev vB₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[2].Tm := cubicalUHomSeq[2].var U₁
theorem vB₁₁_tp : vB₁₁ ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
  (cubicalUHomSeq[2].var_tp U₁).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _)
abbrev B₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq.el (i := 1) (by get_elem_tactic) vB₁₁ vB₁₁_tp

abbrev Γ₂₁ : cubicalUHomSeq.CObj := Γ₁₁.snoc (by get_elem_tactic) B₁₁
abbrev d₂₁ : Γ₂₁.1 ⟶ Γ₁₁.1 := cubicalUHomSeq[1].disp B₁₁
abbrev B₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := d₂₁ ≫ B₁₁
abbrev b₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var B₁₁
theorem b₂₁_tp : b₂₁ ≫ cubicalUHomSeq[1].tp = B₂₁ := cubicalUHomSeq[1].var_tp B₁₁
abbrev Id₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.idIntro 1).Id b₂₁ b₂₁ b₂₁_tp b₂₁_tp

abbrev Γ₃₁ : cubicalUHomSeq.CObj := Γ₂₁.snoc (by get_elem_tactic) Id₂₁
abbrev d₃₁ : Γ₃₁.1 ⟶ Γ₂₁.1 := cubicalUHomSeq[1].disp Id₂₁
abbrev B₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := d₃₁ ≫ B₂₁
abbrev b₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm := d₃₁ ≫ b₂₁
theorem b₃₁_tp : b₃₁ ≫ cubicalUHomSeq[1].tp = B₃₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₃₁ ≫ ·) b₂₁_tp)
abbrev ℓ₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var Id₂₁
theorem ℓ₃₁_tp : ℓ₃₁ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id b₃₁ b₃₁ b₃₁_tp b₃₁_tp :=
  (cubicalUHomSeq[1].var_tp Id₂₁).trans ((cubicalUHomSeq.idIntro 1).Id_comp d₃₁ b₂₁ b₂₁ b₂₁_tp b₂₁_tp)

abbrev S1_₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₃₁.1
abbrev Γ₃₁S1 : cubicalUHomSeq.CObj := Γ₃₁.snoc (by get_elem_tactic) S1_₃₁
abbrev B₃₁S1 : Γ₃₁S1.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq[0].disp S1_₃₁ ≫ B₃₁
abbrev PiS1_₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 0 1).Pi B₃₁S1

abbrev T₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi PiS1_₃₁
abbrev T₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi T₂₁
abbrev T₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1).Pi T₁₁

/-- Closed semantic witness for `S1.rec₁ : (B : Type 1) → (b : B) → Identity B b b → S1 → B`. -/
def rec₁Witness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let body : Γ₃₁S1.1 ⟶ cubicalUHomSeq[1].Tm := cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  have hbody : body ≫ cubicalUHomSeq[1].tp = B₃₁S1 := cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  let f₃ := (cubicalUHomSeq.polyPi 0 1).lam B₃₁S1 body hbody
  let f₂ := (cubicalUHomSeq.polyPi 1 1).lam PiS1_₃₁ f₃ ((cubicalUHomSeq.polyPi 0 1).lam_tp _ _ _)
  let f₁ := (cubicalUHomSeq.polyPi 1 1).lam T₂₁ f₂ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1).lam T₁₁ f₁ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)

theorem rec₁Witness_tp : rec₁Witness ≫ cubicalUHomSeq[2].tp = T₀₁ :=
  (cubicalUHomSeq.polyPi 2 1).lam_tp _ _ _

/-- Evaluated `S1.rec₁ B b ℓ S1.base` over `Γ₃₁` equals `b₃₁` strictly on the nose! -/
def rec₁AppliedAtBase : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  let body : Γ₃₁S1.1 ⟶ cubicalUHomSeq[1].Tm := cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  have hbody : body ≫ cubicalUHomSeq[1].tp = B₃₁S1 := cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  let f₃ := (cubicalUHomSeq.polyPi 0 1).lam B₃₁S1 body hbody
  (cubicalUHomSeq.polyPi 0 1).app B₃₁S1 f₃ ((cubicalUHomSeq.polyPi 0 1).lam_tp _ _ _)
    (cubicalS1BaseTm.{4} Γ₃₁.1) (cubicalS1BaseTm_tp.{4} Γ₃₁.1)

theorem rec₁AppliedAtBase_eq : rec₁AppliedAtBase = b₃₁ := by
  dsimp only [rec₁AppliedAtBase]
  rw [(cubicalUHomSeq.polyPi 0 1).app_lam]
  exact cubicalS1RecTerm_base.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp

theorem rec₁AppliedAtBase_tp : rec₁AppliedAtBase ≫ cubicalUHomSeq[1].tp = B₃₁ := by
  rw [rec₁AppliedAtBase_eq]; exact b₃₁_tp

abbrev BaseId₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1).Id rec₁AppliedAtBase b₃₁ rec₁AppliedAtBase_tp b₃₁_tp
abbrev BaseT₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi BaseId₃₁
abbrev BaseT₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi BaseT₂₁
abbrev BaseT₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1).Pi BaseT₁₁

/-- Closed semantic witness for `S1.rec₁_base` — literally `refl` via `rec₁AppliedAtBase_eq`! -/
def rec₁BaseWitness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let r₃ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.idIntro 1).refl b₃₁ b₃₁_tp
  have hr₃ : r₃ ≫ cubicalUHomSeq[1].tp = BaseId₃₁ := by
    refine ((cubicalUHomSeq.idIntro 1).refl_tp b₃₁ b₃₁_tp).trans ?_
    have hcongr : ∀ (u₁ u₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₃₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₃₁),
        (cubicalUHomSeq.idIntro 1).Id u₁ b₃₁ hu₁ b₃₁_tp = (cubicalUHomSeq.idIntro 1).Id u₂ b₃₁ hu₂ b₃₁_tp := by
      rintro _ _ rfl _ _; rfl
    exact hcongr b₃₁ rec₁AppliedAtBase rec₁AppliedAtBase_eq.symm b₃₁_tp rec₁AppliedAtBase_tp
  let r₂ := (cubicalUHomSeq.polyPi 1 1).lam BaseId₃₁ r₃ hr₃
  let r₁ := (cubicalUHomSeq.polyPi 1 1).lam BaseT₂₁ r₂ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1).lam BaseT₁₁ r₁ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)

theorem rec₁BaseWitness_tp : rec₁BaseWitness ≫ cubicalUHomSeq[2].tp = BaseT₀₁ :=
  (cubicalUHomSeq.polyPi 2 1).lam_tp _ _ _

end CubicalS1RecCtx

/-! ## 3. `Interpretation.ofType` Bridges for Cubical `S¹` & `S²` Axioms -/

section Bridges

private lemma hit_mem_ofTerm_bvar_zero {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (hl : l < cubicalUHomSeq.length + 1)
    (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    cubicalUHomSeq[l].var A ∈ I.ofTerm (Γ.snoc hl A) l (.bvar 0) hl := by
  simp [Interpretation.ofTerm, UHomSeq.CObj.var, UHomSeq.ExtSeq.var]

private lemma hit_mem_ofTerm_bvar_succ {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l l' : Nat} (hl : l < cubicalUHomSeq.length + 1)
    (hl' : l' < cubicalUHomSeq.length + 1)
    (A : Γ.1 ⟶ cubicalUHomSeq[l'].Ty) {i : Nat} {t : Γ.1 ⟶ cubicalUHomSeq[l].Tm}
    (ht : t ∈ I.ofTerm Γ l (.bvar i) hl) :
    cubicalUHomSeq[l'].disp A ≫ t ∈ I.ofTerm (Γ.snoc hl' A) l (.bvar (i + 1)) hl := by
  simp only [Interpretation.ofTerm, UHomSeq.CObj.var, UHomSeq.CObj.snoc, UHomSeq.ExtSeq.var] at ht ⊢
  exact Part.mem_bind_iff.2 ⟨t, ht, by simp⟩

private lemma hit_mem_ofTerm_ax {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (hl : l < cubicalUHomSeq.length + 1)
    {c : χ} {A : SynthLean.Expr χ} {sc : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Tm}
    (hc : I.ax c l hl = some sc) :
    ChosenTerminal.isTerminal.from Γ.1 ≫ sc ∈ I.ofTerm Γ l (.ax c A) hl := by
  simp [Interpretation.ofTerm, hc]

theorem cubicalS1_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {cS1 : χ} (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code) :
    cubicalS1Ty.{4} Γ.1 ∈ I.ofType Γ 0 (.el (.ax cS1 (.univ 0))) := by
  refine I.mem_ofType_el.2 ⟨by get_elem_tactic,
    ChosenTerminal.isTerminal.from Γ.1 ≫ cubicalS1Code,
    hit_mem_ofTerm_ax I (by get_elem_tactic) hS1,
    (Category.assoc _ _ _).trans
      ((congrArg (ChosenTerminal.isTerminal.from Γ.1 ≫ ·) cubicalS1Code_tp).trans
        ((cubicalUHomSeq.homSucc 0).comp_wkU _)),
    cubicalS1Code_el.symm⟩

theorem cubicalS1Base_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 : χ} (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code) :
    cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1 ∈
      I.ofType cubicalUHomSeq.nilCObj 0 (cubicalS1BaseExpr cS1) :=
  cubicalS1_mem_ofType I hS1

theorem cubicalS1Loop_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase : χ}
    (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by get_elem_tactic) = some cubicalS1BaseWitness) :
    (cubicalUHomSeq.idIntro 0).Id cubicalS1BaseWitness cubicalS1BaseWitness
        cubicalS1BaseWitness_tp cubicalS1BaseWitness_tp ∈
      I.ofType cubicalUHomSeq.nilCObj 0 (cubicalS1LoopExpr cS1 cBase) := by
  have hb : cubicalS1BaseWitness ∈ I.ofTerm cubicalUHomSeq.nilCObj 0
      (.ax cBase (.el (.ax cS1 (.univ 0)))) := by
    have h := hit_mem_ofTerm_ax I (Γ := cubicalUHomSeq.nilCObj) (A := .el (.ax cS1 (.univ 0)))
      (by get_elem_tactic) hBase
    have hid : ChosenTerminal.isTerminal.from cubicalUHomSeq.nilCObj.1 = 𝟙 _ :=
      ChosenTerminal.isTerminal.hom_ext _ _
    rwa [hid, Category.id_comp] at h
  exact I.mem_ofType_Id.2 ⟨cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1,
    cubicalS1_mem_ofType I hS1, cubicalS1BaseWitness, hb, cubicalS1BaseWitness, hb,
    cubicalS1BaseWitness_tp, cubicalS1BaseWitness_tp, rfl⟩

theorem cubicalS2_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {cS2 : χ} (hS2 : I.ax cS2 1 (by get_elem_tactic) = some cubicalS2Code) :
    cubicalS2Ty Γ.1 ∈ I.ofType Γ 0 (.el (.ax cS2 (.univ 0))) := by
  refine I.mem_ofType_el.2 ⟨by get_elem_tactic,
    ChosenTerminal.isTerminal.from Γ.1 ≫ cubicalS2Code,
    hit_mem_ofTerm_ax I (by get_elem_tactic) hS2,
    (Category.assoc _ _ _).trans
      ((congrArg (ChosenTerminal.isTerminal.from Γ.1 ≫ ·) cubicalS2Code_tp).trans
        ((cubicalUHomSeq.homSucc 0).comp_wkU _)),
    cubicalS2Code_el.symm⟩

theorem cubicalS2Merid_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cNorth cSouth : χ}
    (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code)
    (hS2 : I.ax cS2 1 (by get_elem_tactic) = some cubicalS2Code)
    (hNorth : I.ax cNorth 0 (by get_elem_tactic) = some cubicalS2NorthWitness)
    (hSouth : I.ax cSouth 0 (by get_elem_tactic) = some cubicalS2SouthWitness) :
    (cubicalUHomSeq.polyPi 0 0).Pi
        ((cubicalUHomSeq.idIntro 0).Id
          (cubicalS2NorthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)))
          (cubicalS2SouthTm (cubicalUHomSeq[0].ext (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)))
          (cubicalS2NorthTm_tp _) (cubicalS2SouthTm_tp _)) ∈
      I.ofType cubicalUHomSeq.nilCObj 0 (cubicalS2MeridExpr cS1 cS2 cNorth cSouth) := by
  let ΓS1 := cubicalUHomSeq.nilCObj.snoc (l := 0) (by get_elem_tactic) (cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1)
  have hN : cubicalS2NorthTm ΓS1.1 ∈ I.ofTerm ΓS1 0 (.ax cNorth (.el (.ax cS2 (.univ 0)))) := by
    have h := hit_mem_ofTerm_ax I (Γ := ΓS1) (A := .el (.ax cS2 (.univ 0))) (by get_elem_tactic) hNorth
    exact cubicalS2NorthTm_comp (ChosenTerminal.isTerminal.from ΓS1.1) ▸ h
  have hS : cubicalS2SouthTm ΓS1.1 ∈ I.ofTerm ΓS1 0 (.ax cSouth (.el (.ax cS2 (.univ 0)))) := by
    have h := hit_mem_ofTerm_ax I (Γ := ΓS1) (A := .el (.ax cS2 (.univ 0))) (by get_elem_tactic) hSouth
    exact cubicalS2SouthTm_comp (ChosenTerminal.isTerminal.from ΓS1.1) ▸ h
  refine I.mem_ofType_pi.2 ⟨rfl, cubicalS1Ty.{4} cubicalUHomSeq.nilCObj.1,
    cubicalS1_mem_ofType I hS1, _, ?_, rfl⟩
  exact I.mem_ofType_Id.2 ⟨cubicalS2Ty ΓS1.1, cubicalS2_mem_ofType I hS2,
    cubicalS2NorthTm ΓS1.1, hN, cubicalS2SouthTm ΓS1.1, hS,
    cubicalS2NorthTm_tp _, cubicalS2SouthTm_tp _, rfl⟩

theorem cubicalS1Rec₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 : χ} (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code) :
    CubicalS1RecCtx.T₀₀ ∈ I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS1RecExpr 0 cS1) := by
  open CubicalS1RecCtx in
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₀ ∈ I.ofTerm Γ₁₀ 1 (.bvar 0) := hit_mem_ofTerm_bvar_zero I (by get_elem_tactic) U₀
  have hB₁ : B₁₀ ∈ I.ofType Γ₁₀ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₁₀, hvB₁, vB₁₀_tp, rfl⟩
  have hvB₂ : d₂₀ ≫ vB₁₀ ∈ I.ofTerm Γ₂₀ 1 (.bvar 1) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) B₁₀ hvB₁
  have htp₂ : (d₂₀ ≫ vB₁₀) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₀ ≫ ·) vB₁₀_tp).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _))
  have hB₂ : B₂₀ ∈ I.ofType Γ₂₀ 0 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, d₂₀ ≫ vB₁₀, hvB₂, htp₂,
      cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) d₂₀ vB₁₀ vB₁₀_tp⟩
  have hb₂ : b₂₀ ∈ I.ofTerm Γ₂₀ 0 (.bvar 0) := hit_mem_ofTerm_bvar_zero I (by get_elem_tactic) B₁₀
  have hId₂ : Id₂₀ ∈ I.ofType Γ₂₀ 0 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨B₂₀, hB₂, b₂₀, hb₂, b₂₀, hb₂, b₂₀_tp, b₂₀_tp, rfl⟩
  have hvB₃ : d₃₀ ≫ d₂₀ ≫ vB₁₀ ∈ I.ofTerm Γ₃₀ 1 (.bvar 2) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) Id₂₀ hvB₂
  have htp₃ : (d₃₀ ≫ d₂₀ ≫ vB₁₀) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₀ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _))
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₀ ≫ d₃₀ ≫ d₂₀ ≫ vB₁₀ ∈ I.ofTerm Γ₃₀S1 1 (.bvar 3) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) S1_₃₀ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₀ ≫ d₃₀ ≫ d₂₀ ≫ vB₁₀) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.homSucc 0).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₀ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _))
  have hB₃S1 : B₃₀S1 ∈ I.ofType Γ₃₀S1 0 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp S1_₃₀ ≫ d₃₀ ≫ d₂₀ ≫ vB₁₀,
      hvB₃S1, htp₃S1, ?_⟩
    dsimp only [B₃₀S1, B₃₀, B₂₀, B₁₀]
    rw [← cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) (cubicalUHomSeq[0].disp S1_₃₀) _ htp₃,
        ← cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) d₃₀ _ htp₂,
        ← cubicalUHomSeq.comp_el (i := 0) (by get_elem_tactic) d₂₀ vB₁₀ vB₁₀_tp]
  have hPi₃ : PiS1_₃₀ ∈ I.ofType Γ₃₀ 0 (.pi 0 0 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))) :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₀, cubicalS1_mem_ofType I hS1, B₃₀S1, hB₃S1, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, T₁₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₀, hB₁, T₂₀, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Id₂₀, hId₂, PiS1_₃₀, hPi₃, rfl⟩

theorem cubicalS1Rec₁_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 : χ} (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code) :
    CubicalS1RecCtx.T₀₁ ∈ I.ofType cubicalUHomSeq.nilCObj 2 (cubicalS1RecExpr 1 cS1) := by
  open CubicalS1RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := hit_mem_ofTerm_bvar_zero I (by get_elem_tactic) U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₁₁, hvB₁, vB₁₁_tp, rfl⟩
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, d₂₁ ≫ vB₁₁, hvB₂, htp₂,
      cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp⟩
  have hb₂ : b₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) := hit_mem_ofTerm_bvar_zero I (by get_elem_tactic) B₁₁
  have hId₂ : Id₂₁ ∈ I.ofType Γ₂₁ 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨B₂₁, hB₂, b₂₁, hb₂, b₂₁, hb₂, b₂₁_tp, b₂₁_tp, rfl⟩
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁S1 2 (.bvar 3) :=
    hit_mem_ofTerm_bvar_succ I (by get_elem_tactic) (by get_elem_tactic) S1_₃₁ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp =
      (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃S1 : B₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁,
      hvB₃S1, htp₃S1, ?_⟩
    dsimp only [B₃₁S1, B₃₁, B₂₁, B₁₁]
    rw [← cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) (cubicalUHomSeq[0].disp S1_₃₁) _ htp₃,
        ← cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₃₁ _ htp₂,
        ← cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp]
  have hPi₃ : PiS1_₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))) :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, B₃₁S1, hB₃S1, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, T₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, T₂₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Id₂₁, hId₂, PiS1_₃₁, hPi₃, rfl⟩

end Bridges

end

end Cubical
