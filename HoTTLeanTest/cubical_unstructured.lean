import HoTTLean.Cubical.UnstructuredId

/-!
# Verification Suite for M4.4: `Model.Unstructured` Structure on `fibU`

Exercises:
1. `fibU_polySigma : PolymorphicSigma fibU fibU fibU`:
   `Sig`, `pair`, `fst`, `snd`, `fst_pair`, `snd_pair`, `pair_fst_snd` on `Bool × Nat`.
2. `fibU_polyPi : PolymorphicPi fibU fibU fibU`:
   `Pi`, `lam`, `app`, `app_lam`, `etaExpand_eq` on `id_Bool : Bool → Bool`.
3. `fibU_polyIdIntro : PolymorphicIdIntro fibU fibU`:
   `Id`, `refl`, `refl_tp`, `Id_comp`, `refl_comp` on `Bool`.
4. `fibU_pathJ` (`fibU_pathJ_tp` & `fibU_pathJ_refl_ofDiscrete`):
   Paulin–Mohring cubical Path-J eliminator with exact discrete β-reduction.
-/

namespace CubicalTest

open CategoryTheory Opposite
open Model Model.UnstructuredUniverse
open Cubical

/-- Constant discrete semantic type `X` in `fibU.{0}` over any context `Γ : cSet.{1}`. -/
noncomputable def discreteTy (X : Type 0) (Γ : cSet.{1}) : Γ ⟶ fibU.{0}.Ty where
  app I := TypeCat.ofHom (fun _ => FibFam.ofDiscrete X I.unop)
  naturality _ _ _ := rfl

/-- Constant discrete semantic term `x : X` in `fibU.{0}` over any context `Γ : cSet.{1}`. -/
noncomputable def discreteTm {X : Type 0} (x : X) (Γ : cSet.{1}) : Γ ⟶ fibU.{0}.Tm where
  app I := TypeCat.ofHom (fun _ => ⟨FibFam.ofDiscrete X I.unop, x⟩)
  naturality _ _ _ := rfl

theorem discreteTm_tp {X : Type 0} (x : X) (Γ : cSet.{1}) :
    discreteTm x Γ ≫ fibU.{0}.tp = discreteTy X Γ :=
  NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl)

/-! ## 1. `PolymorphicSigma` on `fibU` -/

section SigmaTest

variable (Γ : cSet.{1})

noncomputable def boolTy : Γ ⟶ fibU.{0}.Ty := discreteTy Bool Γ
noncomputable def natOverBoolTy : fibU.{0}.ext (boolTy Γ) ⟶ fibU.{0}.Ty :=
  discreteTy Nat (fibU.{0}.ext (boolTy Γ))

noncomputable def boolTimesNatTy : Γ ⟶ fibU.{0}.Ty :=
  fibU_polySigma.Sig (natOverBoolTy Γ)

noncomputable def trueZeroPair : Γ ⟶ fibU.{0}.Tm :=
  fibU_polySigma.pair (natOverBoolTy Γ)
    (discreteTm true Γ) (discreteTm_tp true Γ)
    (discreteTm (0 : Nat) Γ)
    (by
      rw [discreteTm_tp]
      exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl))

theorem trueZeroPair_tp :
    trueZeroPair Γ ≫ fibU.{0}.tp = boolTimesNatTy Γ :=
  fibU_polySigma.pair_tp ..

theorem trueZeroPair_fst :
    fibU_polySigma.fst (natOverBoolTy Γ) (trueZeroPair Γ) (trueZeroPair_tp Γ) =
      discreteTm true Γ :=
  fibU_polySigma.fst_pair ..

theorem trueZeroPair_snd :
    fibU_polySigma.snd (natOverBoolTy Γ) (trueZeroPair Γ) (trueZeroPair_tp Γ) =
      discreteTm (0 : Nat) Γ :=
  fibU_polySigma.snd_pair ..

theorem trueZeroPair_eta :
    fibU_polySigma.pair (natOverBoolTy Γ)
      (fibU_polySigma.fst (natOverBoolTy Γ) (trueZeroPair Γ) (trueZeroPair_tp Γ))
      (fibU_polySigma.fst_tp ..)
      (fibU_polySigma.snd (natOverBoolTy Γ) (trueZeroPair Γ) (trueZeroPair_tp Γ))
      (fibU_polySigma.snd_tp ..) = trueZeroPair Γ :=
  fibU_polySigma.pair_fst_snd ..

end SigmaTest

/-! ## 2. `PolymorphicPi` on `fibU` -/

section PiTest

variable (Γ : cSet.{1})

noncomputable def boolOverBoolTy : fibU.{0}.ext (boolTy Γ) ⟶ fibU.{0}.Ty :=
  discreteTy Bool (fibU.{0}.ext (boolTy Γ))

noncomputable def boolToBoolTy : Γ ⟶ fibU.{0}.Ty :=
  fibU_polyPi.Pi (boolOverBoolTy Γ)

/-- The identity function `λ x : Bool. x` as a semantic term of `fibU_polyPi.Pi (boolOverBoolTy Γ)`. -/
noncomputable def idBoolTm : Γ ⟶ fibU.{0}.Tm :=
  fibU_polyPi.lam (boolOverBoolTy Γ) (fibU.{0}.var (boolTy Γ))
    (by
      rw [fibU.{0}.var_tp]
      exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl))

theorem idBoolTm_tp : idBoolTm Γ ≫ fibU.{0}.tp = boolToBoolTy Γ :=
  fibU_polyPi.lam_tp ..

/-- Strict β-reduction: `(λ x : Bool. x) true = true` in `fibU.{0}`! -/
theorem idBoolTm_app_true :
    fibU_polyPi.app (boolOverBoolTy Γ) (idBoolTm Γ) (idBoolTm_tp Γ)
      (discreteTm true Γ) (discreteTm_tp true Γ) = discreteTm true Γ :=
  (fibU_polyPi.app_lam (boolOverBoolTy Γ) (fibU.{0}.var (boolTy Γ)) _
    (discreteTm true Γ) (discreteTm_tp true Γ)).trans (fibU.{0}.sec_var ..)

/-- Strict η-equality: `etaExpand idBoolTm = idBoolTm` in `fibU.{0}`! -/
theorem idBoolTm_eta :
    fibU_polyPi.etaExpand (boolOverBoolTy Γ) (idBoolTm Γ) (idBoolTm_tp Γ) = idBoolTm Γ :=
  fibU_polyPi.etaExpand_eq ..

end PiTest

/-! ## 3. `PolymorphicIdIntro` & Cubical `Path-J` on `fibU` -/

section IdTest

variable (Γ : cSet.{1})

noncomputable def idTrueTrueTy : Γ ⟶ fibU.{0}.Ty :=
  fibU_polyIdIntro.Id (discreteTm true Γ) (discreteTm true Γ)
    (discreteTm_tp true Γ) (discreteTm_tp true Γ)

noncomputable def reflTrueTm : Γ ⟶ fibU.{0}.Tm :=
  fibU_polyIdIntro.refl (discreteTm true Γ) (discreteTm_tp true Γ)

theorem reflTrueTm_tp : reflTrueTm Γ ≫ fibU.{0}.tp = idTrueTrueTy Γ :=
  fibU_polyIdIntro.refl_tp ..

noncomputable def constNatMotive :
    fibU_polyIdIntro.motiveCtx (discreteTm true Γ) (discreteTm_tp true Γ) ⟶ fibU.{0}.Ty :=
  discreteTy Nat _

noncomputable def pathJOnTrue :
    fibU_polyIdIntro.motiveCtx (discreteTm true Γ) (discreteTm_tp true Γ) ⟶ fibU.{0}.Tm :=
  fibU_pathJ (discreteTm true Γ) (discreteTm_tp true Γ) (constNatMotive Γ)
    (discreteTm (42 : Nat) Γ)
    (by
      rw [discreteTm_tp]
      exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl))

theorem pathJOnTrue_tp : pathJOnTrue Γ ≫ fibU.{0}.tp = constNatMotive Γ :=
  fibU_pathJ_tp ..

/-- Exact discrete β-reduction of `fibU_pathJ` at `refl true`: evaluates to `42` on the nose! -/
theorem pathJOnTrue_refl :
    fibU_polyIdIntro.reflInst (discreteTm true Γ) (discreteTm_tp true Γ) ≫ pathJOnTrue Γ =
      discreteTm (42 : Nat) Γ :=
  fibU_pathJ_refl_ofDiscrete (discreteTm true Γ) (discreteTm_tp true Γ) Nat
    (constNatMotive Γ) (fun _ _ => rfl) (discreteTm (42 : Nat) Γ)
    (by
      rw [discreteTm_tp]
      exact NatTrans.ext (funext fun _ => type_hom_ext fun _ => rfl))

end IdTest

end CubicalTest
