module

public import HoTTLean.Groupoids.SetModel
public import HoTTLean.Groupoids.NatType

/-!
# Natural Numbers (`Nat`, `zero`, `succ`, `natRec`) in `GroupoidModel.SetModel.uHomSeq`

Constructs `NatSeq GroupoidModel.SetModel.uHomSeq` by interpreting `Nat` as the constant small
set `Nat` in `DiscreteU`, and delegating large elimination to `GroupoidModel.NatType`
(lifting level-0 eliminators back along `embed.pb`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.SetModel

open NatType

/-! ## Constant small set `Nat`, `zero`, and `succ` in `DiscreteU` -/

def natTyS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj Nat)

lemma comp_natTyS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ natTyS (Γ := Γ) = natTyS (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ natTyS).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm

lemma natTyS_comp_embed {Γ : Ctx.{4}} :
    natTyS (Γ := Γ) ≫ embed.mapTy = natTy.{3} (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (natTyS (Γ := Γ) ≫ embed.mapTy) =
      toCoreAsSmallEquiv (natTyS (Γ := Γ)) ⋙ discreteFunctor := rfl
  have h2 : toCoreAsSmallEquiv (natTyS (Γ := Γ)) = (Functor.const _).obj Nat :=
    Equiv.apply_symm_apply _ _
  have h3 : toCoreAsSmallEquiv (natTy.{3} (Γ := Γ)) =
      (Functor.const _).obj (Grpd.of (Discrete Nat)) :=
    Equiv.apply_symm_apply _ _
  have hconst : (Functor.const ↑Γ).obj Nat ⋙ discreteFunctor =
      (Functor.const ↑Γ).obj (Grpd.of (Discrete Nat)) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      simp only [Functor.comp_map, Functor.const_obj_map, discreteFunctor]
      exact CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _))
  exact h1.trans ((congrArg (· ⋙ discreteFunctor) h2).trans (hconst.trans h3.symm))

def zeroTmS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift zeroTm.{3} natTyS (zeroTm_tp.{3}.trans natTyS_comp_embed.symm)

lemma zeroTmS_tp {Γ : Ctx.{4}} : zeroTmS (Γ := Γ) ≫ DiscreteU.tp = natTyS (Γ := Γ) :=
  embed.pb.lift_snd ..

lemma zeroTmS_comp_embed {Γ : Ctx.{4}} :
    zeroTmS (Γ := Γ) ≫ embed.mapTm = zeroTm.{3} (Γ := Γ) :=
  embed.pb.lift_fst ..

lemma comp_zeroTmS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ zeroTmS (Γ := Γ) = zeroTmS (Γ := Δ) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, zeroTmS_comp_embed, comp_zeroTm.{3}, zeroTmS_comp_embed]
  · rw [Category.assoc, zeroTmS_tp, comp_natTyS, zeroTmS_tp]

lemma natTmS_embed_tp {Γ : Ctx.{4}} (n : Γ ⟶ DiscreteU.Tm)
    (hn : n ≫ DiscreteU.tp = natTyS) :
    (n ≫ embed.mapTm) ≫ U.{0, 4}.tp = natTy.{3} := by
  rw [Category.assoc, embed.pb.w, ← Category.assoc, hn, natTyS_comp_embed]

def succTmS {Γ : Ctx.{4}} (n : Γ ⟶ DiscreteU.Tm)
    (hn : n ≫ DiscreteU.tp = natTyS) : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift
    (succTm.{3} (n ≫ embed.mapTm) (natTmS_embed_tp n hn))
    natTyS
    ((succTm_tp.{3} ..).trans natTyS_comp_embed.symm)

lemma succTmS_tp {Γ : Ctx.{4}} (n : Γ ⟶ DiscreteU.Tm)
    (hn : n ≫ DiscreteU.tp = natTyS) :
    succTmS n hn ≫ DiscreteU.tp = natTyS :=
  embed.pb.lift_snd ..

lemma succTmS_comp_embed {Γ : Ctx.{4}} (n : Γ ⟶ DiscreteU.Tm)
    (hn : n ≫ DiscreteU.tp = natTyS) :
    succTmS n hn ≫ embed.mapTm = succTm.{3} (n ≫ embed.mapTm) (natTmS_embed_tp n hn) :=
  embed.pb.lift_fst ..

lemma comp_succTmS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (n : Γ ⟶ DiscreteU.Tm)
    (hn : n ≫ DiscreteU.tp = natTyS) :
    σ ≫ succTmS n hn = succTmS (σ ≫ n) (by rw [Category.assoc, hn, comp_natTyS]) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, succTmS_comp_embed, succTmS_comp_embed]
    have haux : ∀ (m : Δ ⟶ U.{0, 4}.Tm) (hm : m ≫ U.{0, 4}.tp = natTy.{3}),
        σ ≫ (n ≫ embed.mapTm) = m →
        σ ≫ succTm.{3} (n ≫ embed.mapTm) (natTmS_embed_tp n hn) = succTm.{3} m hm := by
      rintro _ _ rfl
      exact comp_succTm.{3} σ (n ≫ embed.mapTm) (natTmS_embed_tp n hn)
    exact haux _ _ (Category.assoc σ n embed.mapTm).symm
  · rw [Category.assoc, succTmS_tp, comp_natTyS, succTmS_tp]

/-! ## Transported `natRecU` along `N = natTy` -/

section Transport

universe v

def natRecU_of_eq {Γ : Ctx.{max 3 v + 1}} {N : Γ ⟶ U.{0, max 3 v + 1}.Ty}
    (hN : N = natTy.{max 3 v})
    (M : U.{0, max 3 v + 1}.ext N ⟶ U.{v, max 3 v + 1}.Ty)
    (z : Γ ⟶ U.{v, max 3 v + 1}.Tm)
    (hz : z ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec N zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hN.symm) ≫ M)
    (step : U.{v, max 3 v + 1}.ext M ⟶ U.{v, max 3 v + 1}.Tm)
    (hstep : step ≫ U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp M ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp N) N
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var N)
            (by rw [UnstructuredUniverse.var_tp, hN, comp_natTy]))
          (by rw [succTm_tp, hN, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max 3 v + 1}.Tm) (hn : n ≫ U.{0, max 3 v + 1}.tp = N) :
    Γ ⟶ U.{v, max 3 v + 1}.Tm := by
  subst hN
  exact natRecU.{v, 3} M z hz step hstep n hn

lemma natRecU_of_eq_tp {Γ : Ctx.{max 3 v + 1}} {N : Γ ⟶ U.{0, max 3 v + 1}.Ty}
    (hN : N = natTy.{max 3 v})
    (M : U.{0, max 3 v + 1}.ext N ⟶ U.{v, max 3 v + 1}.Ty)
    (z : Γ ⟶ U.{v, max 3 v + 1}.Tm)
    (hz : z ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec N zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hN.symm) ≫ M)
    (step : U.{v, max 3 v + 1}.ext M ⟶ U.{v, max 3 v + 1}.Tm)
    (hstep : step ≫ U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp M ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp N) N
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var N)
            (by rw [UnstructuredUniverse.var_tp, hN, comp_natTy]))
          (by rw [succTm_tp, hN, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max 3 v + 1}.Tm) (hn : n ≫ U.{0, max 3 v + 1}.tp = N) :
    natRecU_of_eq.{v} hN M z hz step hstep n hn ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec N n hn ≫ M := by
  subst hN
  exact natRecU_tp.{v, 3} M z hz step hstep n hn

lemma natRecU_of_eq_zero {Γ : Ctx.{max 3 v + 1}} {N : Γ ⟶ U.{0, max 3 v + 1}.Ty}
    (hN : N = natTy.{max 3 v})
    (M : U.{0, max 3 v + 1}.ext N ⟶ U.{v, max 3 v + 1}.Ty)
    (z : Γ ⟶ U.{v, max 3 v + 1}.Tm)
    (hz : z ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec N zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hN.symm) ≫ M)
    (step : U.{v, max 3 v + 1}.ext M ⟶ U.{v, max 3 v + 1}.Tm)
    (hstep : step ≫ U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp M ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp N) N
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var N)
            (by rw [UnstructuredUniverse.var_tp, hN, comp_natTy]))
          (by rw [succTm_tp, hN, comp_natTy]) ≫ M) :
    natRecU_of_eq.{v} hN M z hz step hstep zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hN.symm) = z := by
  subst hN
  exact natRecU_zero.{v, 3} M z hz step hstep

lemma natRecU_of_eq_succ {Γ : Ctx.{max 3 v + 1}} {N : Γ ⟶ U.{0, max 3 v + 1}.Ty}
    (hN : N = natTy.{max 3 v})
    (M : U.{0, max 3 v + 1}.ext N ⟶ U.{v, max 3 v + 1}.Ty)
    (z : Γ ⟶ U.{v, max 3 v + 1}.Tm)
    (hz : z ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec N zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hN.symm) ≫ M)
    (step : U.{v, max 3 v + 1}.ext M ⟶ U.{v, max 3 v + 1}.Tm)
    (hstep : step ≫ U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp M ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp N) N
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var N)
            (by rw [UnstructuredUniverse.var_tp, hN, comp_natTy]))
          (by rw [succTm_tp, hN, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max 3 v + 1}.Tm) (hn : n ≫ U.{0, max 3 v + 1}.tp = N) :
    natRecU_of_eq.{v} hN M z hz step hstep
      (succTm.{max 3 v} n (hn.trans hN)) ((succTm_tp.{max 3 v} ..).trans hN.symm) =
      U.{v, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.sec N n hn) M
        (natRecU_of_eq.{v} hN M z hz step hstep n hn)
        (natRecU_of_eq_tp.{v} hN M z hz step hstep n hn) ≫ step := by
  subst hN
  exact natRecU_succ.{v, 3} M z hz step hstep n hn

lemma comp_natRecU_of_eq {Δ Γ : Ctx.{max 3 v + 1}} (σ : Δ ⟶ Γ)
    {NΓ : Γ ⟶ U.{0, max 3 v + 1}.Ty} {NΔ : Δ ⟶ U.{0, max 3 v + 1}.Ty}
    (hNΓ : NΓ = natTy.{max 3 v}) (hNΔ : NΔ = natTy.{max 3 v})
    (hcomp : σ ≫ NΓ = NΔ)
    (M : U.{0, max 3 v + 1}.ext NΓ ⟶ U.{v, max 3 v + 1}.Ty)
    (z : Γ ⟶ U.{v, max 3 v + 1}.Tm)
    (hz : z ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec NΓ zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hNΓ.symm) ≫ M)
    (step : U.{v, max 3 v + 1}.ext M ⟶ U.{v, max 3 v + 1}.Tm)
    (hstep : step ≫ U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp M ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp NΓ) NΓ
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var NΓ)
            (by rw [UnstructuredUniverse.var_tp, hNΓ, comp_natTy]))
          (by rw [succTm_tp, hNΓ, comp_natTy]) ≫ M)
    (n : Γ ⟶ U.{0, max 3 v + 1}.Tm) (hn : n ≫ U.{0, max 3 v + 1}.tp = NΓ)
    (hz' : (σ ≫ z) ≫ U.{v, max 3 v + 1}.tp =
      U.{0, max 3 v + 1}.sec NΔ zeroTm.{max 3 v} (zeroTm_tp.{max 3 v}.trans hNΔ.symm) ≫
        (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp ≫ M))
    (hstep' : (U.{v, max 3 v + 1}.substWk
          (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp) M _ rfl ≫ step) ≫
        U.{v, max 3 v + 1}.tp =
      U.{v, max 3 v + 1}.disp (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp ≫ M) ≫
        U.{0, max 3 v + 1}.substCons (U.{0, max 3 v + 1}.disp NΔ) NΔ
          (succTm.{max 3 v} (U.{0, max 3 v + 1}.var NΔ)
            (by rw [UnstructuredUniverse.var_tp, hNΔ, comp_natTy]))
          (by rw [succTm_tp, hNΔ, comp_natTy]) ≫
        (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp ≫ M))
    (hn' : (σ ≫ n) ≫ U.{0, max 3 v + 1}.tp = NΔ) :
    σ ≫ natRecU_of_eq.{v} hNΓ M z hz step hstep n hn =
      natRecU_of_eq.{v} hNΔ
        (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp ≫ M)
        (σ ≫ z) hz'
        (U.{v, max 3 v + 1}.substWk
          (U.{0, max 3 v + 1}.substWk σ NΓ NΔ hcomp) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  subst hNΓ; subst hNΔ
  exact comp_natRecU.{v, 3} σ M z hz step hstep n hn hz' hstep' hn'

lemma natRecU_of_eq_congr_n {Γ : Ctx.{max 3 v + 1}} {N : Γ ⟶ U.{0, max 3 v + 1}.Ty}
    (hN : N = natTy.{max 3 v})
    (M : U.{0, max 3 v + 1}.ext N ⟶ U.{v, max 3 v + 1}.Ty)
    (z hz step hstep)
    {n₁ n₂ : Γ ⟶ U.{0, max 3 v + 1}.Tm}
    (hn₁ : n₁ ≫ U.{0, max 3 v + 1}.tp = N)
    (hn₂ : n₂ ≫ U.{0, max 3 v + 1}.tp = N)
    (heq : n₁ = n₂) :
    natRecU_of_eq.{v} hN M z hz step hstep n₁ hn₁ =
      natRecU_of_eq.{v} hN M z hz step hstep n₂ hn₂ := by
  subst heq; rfl

end Transport

/-! ## Helpers converting `DiscreteU` premises to `U.{0, 4}` premises -/

lemma sec_zeroS_eq {Γ : Ctx.{4}} :
    DiscreteU.sec (natTyS (Γ := Γ)) zeroTmS zeroTmS_tp =
      U.{0, 4}.sec (natTyS (Γ := Γ) ≫ embed.mapTy) zeroTm.{3}
        (zeroTm_tp.{3}.trans natTyS_comp_embed.symm) := by
  rw [DiscreteU_sec_eq]
  congr 1
  exact zeroTmS_comp_embed

lemma substCons_succS_eq {Γ : Ctx.{4}} :
    DiscreteU.substCons (DiscreteU.disp (natTyS (Γ := Γ))) natTyS
      (succTmS (DiscreteU.var natTyS) (by rw [UnstructuredUniverse.var_tp, comp_natTyS]))
      (by rw [succTmS_tp, comp_natTyS]) =
    U.{0, 4}.substCons (U.{0, 4}.disp (natTyS (Γ := Γ) ≫ embed.mapTy)) (natTyS (Γ := Γ) ≫ embed.mapTy)
      (succTm.{3} (U.{0, 4}.var (natTyS (Γ := Γ) ≫ embed.mapTy))
        (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
      (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) := by
  rw [DiscreteU_substCons_eq]
  congr 1
  rw [succTmS_comp_embed]
  have haux : ∀ (v : DiscreteU.ext (natTyS (Γ := Γ)) ⟶ U.{0, 4}.Tm)
      (hv : v ≫ U.{0, 4}.tp = natTy.{3}),
      v = U.{0, 4}.var (natTyS (Γ := Γ) ≫ embed.mapTy) →
      succTm.{3} v hv =
        succTm.{3} (U.{0, 4}.var (natTyS (Γ := Γ) ≫ embed.mapTy))
          (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]) := by
    rintro _ _ rfl; rfl
  exact haux _ _ (DiscreteU_var_comp_embed natTyS)

/-! ## Level-0 recursor `natRecS0` in `DiscreteU` -/

def natRecS0 {Γ : Ctx.{4}} (M : DiscreteU.ext (natTyS (Γ := Γ)) ⟶ DiscreteU.Ty)
    (z : Γ ⟶ DiscreteU.Tm)
    (hz : z ≫ DiscreteU.tp = DiscreteU.sec natTyS zeroTmS zeroTmS_tp ≫ M)
    (step : DiscreteU.ext M ⟶ DiscreteU.Tm)
    (hstep : step ≫ DiscreteU.tp =
      DiscreteU.disp M ≫
        DiscreteU.substCons (DiscreteU.disp natTyS) natTyS
          (succTmS (DiscreteU.var natTyS) (by rw [UnstructuredUniverse.var_tp, comp_natTyS]))
          (by rw [succTmS_tp, comp_natTyS]) ≫ M)
    (n : Γ ⟶ DiscreteU.Tm) (hn : n ≫ DiscreteU.tp = natTyS) : Γ ⟶ DiscreteU.Tm :=
  have hz' : (z ≫ embed.mapTm) ≫ U.{0, 4}.tp =
      U.{0, 4}.sec (natTyS ≫ embed.mapTy) zeroTm.{3} (zeroTm_tp.{3}.trans natTyS_comp_embed.symm) ≫
        (M ≫ embed.mapTy) := by
    rw [Category.assoc, embed.pb.w, ← Category.assoc, hz, Category.assoc, sec_zeroS_eq]; rfl
  have hstep' : (step ≫ embed.mapTm) ≫ U.{0, 4}.tp =
      U.{0, 4}.disp (M ≫ embed.mapTy) ≫
        U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
          (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
            (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
          (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (M ≫ embed.mapTy) := by
    rw [Category.assoc, embed.pb.w, ← Category.assoc, hstep, Category.assoc, Category.assoc,
      ← substCons_succS_eq]
    rfl
  embed.pb.lift
    (natRecU_of_eq.{0} natTyS_comp_embed (M ≫ embed.mapTy) (z ≫ embed.mapTm) hz'
      (step ≫ embed.mapTm) hstep' (n ≫ embed.mapTm)
      ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm))
    (DiscreteU.sec natTyS n hn ≫ M)
    ((natRecU_of_eq_tp.{0} ..).trans
      ((congrArg (· ≫ (M ≫ embed.mapTy)) (DiscreteU_sec_eq natTyS n hn).symm).trans
        (Category.assoc ..).symm))

lemma natRecS0_tp {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS0 (Γ := Γ) M z hz step hstep n hn ≫ DiscreteU.tp =
      DiscreteU.sec natTyS n hn ≫ M :=
  embed.pb.lift_snd ..

lemma natRecS0_zero {Γ : Ctx.{4}} (M z hz step hstep) :
    natRecS0 (Γ := Γ) M z hz step hstep zeroTmS zeroTmS_tp = z := by
  apply embed.pb.hom_ext
  · dsimp only [natRecS0]
    rw [embed.pb.lift_fst]
    exact (natRecU_of_eq_congr_n.{0} natTyS_comp_embed (M ≫ embed.mapTy) (z ≫ embed.mapTm) _
      (step ≫ embed.mapTm) _ _ _ zeroTmS_comp_embed).trans
      (natRecU_of_eq_zero.{0} natTyS_comp_embed (M ≫ embed.mapTy) (z ≫ embed.mapTm) _
        (step ≫ embed.mapTm) _)
  · exact (natRecS0_tp M z hz step hstep zeroTmS zeroTmS_tp).trans hz.symm

set_option backward.isDefEq.respectTransparency false in
lemma natRecS0_succ {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS0 (Γ := Γ) M z hz step hstep (succTmS n hn) (succTmS_tp n hn) =
      DiscreteU.substCons (DiscreteU.sec natTyS n hn) M
        (natRecS0 M z hz step hstep n hn) (natRecS0_tp M z hz step hstep n hn) ≫ step := by
  apply embed.pb.hom_ext
  · rw [Category.assoc]
    dsimp only [natRecS0]
    rw [embed.pb.lift_fst]
    refine (natRecU_of_eq_congr_n.{0} natTyS_comp_embed (M ≫ embed.mapTy) (z ≫ embed.mapTm) _
      (step ≫ embed.mapTm) _ _ ((succTm_tp.{3} ..).trans natTyS_comp_embed.symm)
      (succTmS_comp_embed n hn)).trans ?_
    refine (natRecU_of_eq_succ.{0} natTyS_comp_embed (M ≫ embed.mapTy) (z ≫ embed.mapTm) _
      (step ≫ embed.mapTm) _ (n ≫ embed.mapTm)
      ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)).trans ?_
    congr 1
    rw [DiscreteU_substCons_eq]
    congr 1
    · exact (DiscreteU_sec_eq natTyS n hn).symm
    · exact (embed.pb.lift_fst ..).symm
  · rw [natRecS0_tp, Category.assoc, hstep, ← Category.assoc, ← Category.assoc,
      UnstructuredUniverse.substCons_disp, Category.assoc, ← Category.assoc _ _ M]
    congr 1
    apply (DiscreteU.disp_pullback natTyS).hom_ext
    · rw [Category.assoc, UnstructuredUniverse.substCons_var, UnstructuredUniverse.sec_var,
        comp_succTmS]
      have hvar : DiscreteU.sec natTyS n hn ≫ DiscreteU.var natTyS = n :=
        UnstructuredUniverse.sec_var ..
      have haux : ∀ (m : Γ ⟶ DiscreteU.Tm) (hm : m ≫ DiscreteU.tp = natTyS),
          m = n → succTmS m hm = succTmS n hn := by
        rintro _ _ rfl; rfl
      exact (haux _ _ hvar).symm
    · rw [Category.assoc, UnstructuredUniverse.substCons_disp,
        UnstructuredUniverse.sec_disp, UnstructuredUniverse.sec_disp]

set_option backward.isDefEq.respectTransparency false in
lemma comp_natRecS0 {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (M z hz step hstep n hn hz' hstep' hn') :
    σ ≫ natRecS0 (Γ := Γ) M z hz step hstep n hn =
      natRecS0 (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M)
        (σ ≫ z) hz'
        (DiscreteU.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  apply embed.pb.hom_ext
  · rw [Category.assoc]
    dsimp only [natRecS0]
    rw [embed.pb.lift_fst, embed.pb.lift_fst]
    have hcomp : σ ≫ (natTyS (Γ := Γ) ≫ embed.mapTy) = natTyS (Γ := Δ) ≫ embed.mapTy := by
      rw [← Category.assoc, comp_natTyS]
    have hsw : U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp =
        DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) :=
      (DiscreteU_substWk_eq ..).symm
    have hM : U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp ≫
          (M ≫ embed.mapTy) =
        (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) ≫ embed.mapTy := by
      rw [Category.assoc, hsw]
    have hstep_eq : HEq
        (U.{0, 4}.substWk
          (U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp)
          (M ≫ embed.mapTy) _ rfl ≫ (step ≫ embed.mapTm))
        ((DiscreteU.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step) ≫
          embed.mapTm) := by
      have haux : ∀ (τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ)))
          (hτ : τ₁ = τ₂),
          HEq
            (U.{0, 4}.substWk τ₁ (M ≫ embed.mapTy) (τ₁ ≫ (M ≫ embed.mapTy)) rfl ≫ (step ≫ embed.mapTm))
            ((DiscreteU.substWk τ₂ M (τ₂ ≫ M) rfl ≫ step) ≫ embed.mapTm) := by
        rintro τ _ rfl
        rw [Category.assoc, DiscreteU_substWk_eq]
        have h2 : ∀ (B₁ B₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ U.{0, 4}.Ty)
            (p₁ : τ ≫ (M ≫ embed.mapTy) = B₁) (p₂ : τ ≫ (M ≫ embed.mapTy) = B₂) (he : B₁ = B₂),
            HEq (U.{0, 4}.substWk τ (M ≫ embed.mapTy) B₁ p₁ ≫ (step ≫ embed.mapTm))
                (U.{0, 4}.substWk τ (M ≫ embed.mapTy) B₂ p₂ ≫ (step ≫ embed.mapTm)) := by
          rintro _ _ _ _ rfl; exact HEq.rfl
        exact h2 _ _ rfl (Category.assoc ..).symm (Category.assoc ..).symm
      exact haux _ _ hsw
    have hcongr : ∀ {M₁ M₂ : U.{0, 4}.ext (natTyS (Γ := Δ) ≫ embed.mapTy) ⟶ U.{0, 4}.Ty}
        (hMeq : M₁ = M₂)
        {z₁ z₂ : Δ ⟶ U.{0, 4}.Tm} (hzeq : z₁ = z₂)
        (hz₁ hz₂)
        {s₁ : U.{0, 4}.ext M₁ ⟶ U.{0, 4}.Tm} {s₂ : U.{0, 4}.ext M₂ ⟶ U.{0, 4}.Tm}
        (hseq : HEq s₁ s₂)
        (hs₁ hs₂)
        {n₁ n₂ : Δ ⟶ U.{0, 4}.Tm} (hneq : n₁ = n₂) (hn₁ hn₂),
        natRecU_of_eq.{0} natTyS_comp_embed M₁ z₁ hz₁ s₁ hs₁ n₁ hn₁ =
          natRecU_of_eq.{0} natTyS_comp_embed M₂ z₂ hz₂ s₂ hs₂ n₂ hn₂ := by
      rintro M₁ _ rfl z₁ _ rfl hz₁ hz₂ s₁ _ rfl hs₁ hs₂ n₁ _ rfl hn₁ hn₂
      rfl
    refine (comp_natRecU_of_eq.{0} σ natTyS_comp_embed natTyS_comp_embed hcomp
      (M ≫ embed.mapTy) (z ≫ embed.mapTm) _ (step ≫ embed.mapTm) _ (n ≫ embed.mapTm)
      ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)
      (by
        rw [← Category.assoc, Category.assoc (σ ≫ z), embed.pb.w, ← Category.assoc (σ ≫ z),
          hz', Category.assoc, sec_zeroS_eq, hsw]; rfl)
      (by
        have hstep'' : ((DiscreteU.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step) ≫
              embed.mapTm) ≫ U.{0, 4}.tp =
            U.{0, 4}.disp ((DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) ≫ embed.mapTy) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫
              ((DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) ≫ embed.mapTy) :=
          (Category.assoc _ embed.mapTm U.{0, 4}.tp).trans
            ((congrArg (_ ≫ ·) embed.pb.w).trans
              ((Category.assoc _ DiscreteU.tp embed.mapTy).symm.trans
                ((congrArg (· ≫ embed.mapTy) hstep').trans
                  ((Category.assoc ..).trans
                    (congrArg (DiscreteU.disp _ ≫ ·)
                      ((Category.assoc ..).trans
                        (congrArg (· ≫ ((DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) ≫ embed.mapTy))
                          substCons_succS_eq)))))))
        have htr : ∀ {M₁ M₂ : U.{0, 4}.ext (natTyS (Γ := Δ) ≫ embed.mapTy) ⟶ U.{0, 4}.Ty}
            (hMeq : M₁ = M₂)
            {s₁ : U.{0, 4}.ext M₁ ⟶ U.{0, 4}.Tm} {s₂ : U.{0, 4}.ext M₂ ⟶ U.{0, 4}.Tm}
            (hseq : HEq s₁ s₂),
            s₂ ≫ U.{0, 4}.tp =
              U.{0, 4}.disp M₂ ≫
                U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                  (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                    (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                  (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ M₂ →
            s₁ ≫ U.{0, 4}.tp =
              U.{0, 4}.disp M₁ ≫
                U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                  (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                    (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                  (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ M₁ := by
          rintro _ _ rfl _ _ rfl h; exact h
        exact htr hM hstep_eq hstep'')
      (by rw [Category.assoc, (natTmS_embed_tp n hn).trans natTyS_comp_embed.symm, hcomp])).trans ?_
    exact hcongr hM (Category.assoc σ z embed.mapTm).symm _ _ hstep_eq _ _
      (Category.assoc σ n embed.mapTm).symm _ _
  · rw [Category.assoc, natRecS0_tp, natRecS0_tp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ M) (DiscreteU.comp_sec σ natTyS natTyS (comp_natTyS σ) n hn)

/-! ## Concrete higher-level recursors `natRecS1`, `natRecS2`, `natRecS3` -/

def natRecS1 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (natTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{1, 4}.Ty)
    (z : Γ ⟶ U.{1, 4}.Tm)
    (hz : z ≫ U.{1, 4}.tp = DiscreteU.sec natTyS zeroTmS zeroTmS_tp ≫ M)
    (step : U.{1, 4}.ext M ⟶ U.{1, 4}.Tm)
    (hstep : step ≫ U.{1, 4}.tp =
      U.{1, 4}.disp M ≫
        DiscreteU.substCons (DiscreteU.disp natTyS) natTyS
          (succTmS (DiscreteU.var natTyS) (by rw [UnstructuredUniverse.var_tp, comp_natTyS]))
          (by rw [succTmS_tp, comp_natTyS]) ≫ M)
    (n : Γ ⟶ DiscreteU.Tm) (hn : n ≫ DiscreteU.tp = natTyS) : Γ ⟶ U.{1, 4}.Tm :=
  natRecU_of_eq.{1} natTyS_comp_embed M z (by rw [hz, sec_zeroS_eq]; rfl)
    step (by rw [hstep, substCons_succS_eq]; rfl)
    (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)

lemma natRecS1_tp {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS1 (Γ := Γ) M z hz step hstep n hn ≫ U.{1, 4}.tp = DiscreteU.sec natTyS n hn ≫ M :=
  (natRecU_of_eq_tp.{1} ..).trans (congrArg (· ≫ M) (DiscreteU_sec_eq natTyS n hn).symm)

lemma natRecS1_zero {Γ : Ctx.{4}} (M z hz step hstep) :
    natRecS1 (Γ := Γ) M z hz step hstep zeroTmS zeroTmS_tp = z := by
  dsimp only [natRecS1]
  exact (natRecU_of_eq_congr_n.{1} natTyS_comp_embed M z _ step _ _
    (zeroTm_tp.{3}.trans natTyS_comp_embed.symm) zeroTmS_comp_embed).trans
    (natRecU_of_eq_zero.{1} natTyS_comp_embed M z _ step _)

lemma natRecS1_succ {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS1 (Γ := Γ) M z hz step hstep (succTmS n hn) (succTmS_tp n hn) =
      U.{1, 4}.substCons (DiscreteU.sec natTyS n hn) M
        (natRecS1 M z hz step hstep n hn) (natRecS1_tp M z hz step hstep n hn) ≫ step := by
  dsimp only [natRecS1]
  refine (natRecU_of_eq_congr_n.{1} natTyS_comp_embed M z _ step _ _
    ((succTm_tp.{3} ..).trans natTyS_comp_embed.symm) (succTmS_comp_embed n hn)).trans ?_
  rw [natRecU_of_eq_succ.{1}]
  congr 1; congr 1; exact (DiscreteU_sec_eq natTyS n hn).symm

lemma comp_natRecS1 {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (M z hz step hstep n hn hz' hstep' hn') :
    σ ≫ natRecS1 (Γ := Γ) M z hz step hstep n hn =
      natRecS1 (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) (σ ≫ z) hz'
        (U.{1, 4}.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  dsimp only [natRecS1]
  have hcomp : σ ≫ (natTyS (Γ := Γ) ≫ embed.mapTy) = natTyS (Γ := Δ) ≫ embed.mapTy := by
    rw [← Category.assoc, comp_natTyS]
  have hsw : U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp =
      DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) := (DiscreteU_substWk_eq ..).symm
  have hcongr : ∀ {τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ))}
      (hτ : τ₁ = τ₂) (hz₁ hz₂ hs₁ hs₂)
      {n₁ n₂ : Δ ⟶ U.{0, 4}.Tm} (hneq : n₁ = n₂) (hn₁ hn₂),
      natRecU_of_eq.{1} natTyS_comp_embed (τ₁ ≫ M) (σ ≫ z) hz₁
        (U.{1, 4}.substWk τ₁ M (τ₁ ≫ M) rfl ≫ step) hs₁ n₁ hn₁ =
      natRecU_of_eq.{1} natTyS_comp_embed (τ₂ ≫ M) (σ ≫ z) hz₂
        (U.{1, 4}.substWk τ₂ M (τ₂ ≫ M) rfl ≫ step) hs₂ n₂ hn₂ := by
    rintro τ _ rfl hz₁ hz₂ hs₁ hs₂ n₁ _ rfl hn₁ hn₂; rfl
  refine (comp_natRecU_of_eq.{1} σ natTyS_comp_embed natTyS_comp_embed hcomp
    M z _ step _ (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)
    (by rw [hz', sec_zeroS_eq, hsw]; rfl)
    (by
      have hstep'' := hstep'
      rw [substCons_succS_eq] at hstep''
      have haux : ∀ (τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ)))
          (hτ : τ₁ = τ₂),
          (U.{1, 4}.substWk τ₂ M _ rfl ≫ step) ≫ U.{1, 4}.tp =
            U.{1, 4}.disp (τ₂ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₂ ≫ M) →
          (U.{1, 4}.substWk τ₁ M _ rfl ≫ step) ≫ U.{1, 4}.tp =
            U.{1, 4}.disp (τ₁ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₁ ≫ M) := by
        rintro _ _ rfl h; exact h
      exact haux _ _ hsw hstep'')
    (by rw [Category.assoc, (natTmS_embed_tp n hn).trans natTyS_comp_embed.symm, hcomp])).trans ?_
  exact hcongr hsw _ _ _ _ (Category.assoc σ n embed.mapTm).symm _ _

def natRecS2 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (natTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{2, 4}.Ty)
    (z : Γ ⟶ U.{2, 4}.Tm)
    (hz : z ≫ U.{2, 4}.tp = DiscreteU.sec natTyS zeroTmS zeroTmS_tp ≫ M)
    (step : U.{2, 4}.ext M ⟶ U.{2, 4}.Tm)
    (hstep : step ≫ U.{2, 4}.tp =
      U.{2, 4}.disp M ≫
        DiscreteU.substCons (DiscreteU.disp natTyS) natTyS
          (succTmS (DiscreteU.var natTyS) (by rw [UnstructuredUniverse.var_tp, comp_natTyS]))
          (by rw [succTmS_tp, comp_natTyS]) ≫ M)
    (n : Γ ⟶ DiscreteU.Tm) (hn : n ≫ DiscreteU.tp = natTyS) : Γ ⟶ U.{2, 4}.Tm :=
  natRecU_of_eq.{2} natTyS_comp_embed M z (by rw [hz, sec_zeroS_eq]; rfl)
    step (by rw [hstep, substCons_succS_eq]; rfl)
    (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)

lemma natRecS2_tp {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS2 (Γ := Γ) M z hz step hstep n hn ≫ U.{2, 4}.tp = DiscreteU.sec natTyS n hn ≫ M :=
  (natRecU_of_eq_tp.{2} ..).trans (congrArg (· ≫ M) (DiscreteU_sec_eq natTyS n hn).symm)

lemma natRecS2_zero {Γ : Ctx.{4}} (M z hz step hstep) :
    natRecS2 (Γ := Γ) M z hz step hstep zeroTmS zeroTmS_tp = z := by
  dsimp only [natRecS2]
  exact (natRecU_of_eq_congr_n.{2} natTyS_comp_embed M z _ step _ _
    (zeroTm_tp.{3}.trans natTyS_comp_embed.symm) zeroTmS_comp_embed).trans
    (natRecU_of_eq_zero.{2} natTyS_comp_embed M z _ step _)

lemma natRecS2_succ {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS2 (Γ := Γ) M z hz step hstep (succTmS n hn) (succTmS_tp n hn) =
      U.{2, 4}.substCons (DiscreteU.sec natTyS n hn) M
        (natRecS2 M z hz step hstep n hn) (natRecS2_tp M z hz step hstep n hn) ≫ step := by
  dsimp only [natRecS2]
  refine (natRecU_of_eq_congr_n.{2} natTyS_comp_embed M z _ step _ _
    ((succTm_tp.{3} ..).trans natTyS_comp_embed.symm) (succTmS_comp_embed n hn)).trans ?_
  rw [natRecU_of_eq_succ.{2}]
  congr 1; congr 1; exact (DiscreteU_sec_eq natTyS n hn).symm

lemma comp_natRecS2 {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (M z hz step hstep n hn hz' hstep' hn') :
    σ ≫ natRecS2 (Γ := Γ) M z hz step hstep n hn =
      natRecS2 (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) (σ ≫ z) hz'
        (U.{2, 4}.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  dsimp only [natRecS2]
  have hcomp : σ ≫ (natTyS (Γ := Γ) ≫ embed.mapTy) = natTyS (Γ := Δ) ≫ embed.mapTy := by
    rw [← Category.assoc, comp_natTyS]
  have hsw : U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp =
      DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) := (DiscreteU_substWk_eq ..).symm
  have hcongr : ∀ {τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ))}
      (hτ : τ₁ = τ₂) (hz₁ hz₂ hs₁ hs₂)
      {n₁ n₂ : Δ ⟶ U.{0, 4}.Tm} (hneq : n₁ = n₂) (hn₁ hn₂),
      natRecU_of_eq.{2} natTyS_comp_embed (τ₁ ≫ M) (σ ≫ z) hz₁
        (U.{2, 4}.substWk τ₁ M (τ₁ ≫ M) rfl ≫ step) hs₁ n₁ hn₁ =
      natRecU_of_eq.{2} natTyS_comp_embed (τ₂ ≫ M) (σ ≫ z) hz₂
        (U.{2, 4}.substWk τ₂ M (τ₂ ≫ M) rfl ≫ step) hs₂ n₂ hn₂ := by
    rintro τ _ rfl hz₁ hz₂ hs₁ hs₂ n₁ _ rfl hn₁ hn₂; rfl
  refine (comp_natRecU_of_eq.{2} σ natTyS_comp_embed natTyS_comp_embed hcomp
    M z _ step _ (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)
    (by rw [hz', sec_zeroS_eq, hsw]; rfl)
    (by
      have hstep'' := hstep'
      rw [substCons_succS_eq] at hstep''
      have haux : ∀ (τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ)))
          (hτ : τ₁ = τ₂),
          (U.{2, 4}.substWk τ₂ M _ rfl ≫ step) ≫ U.{2, 4}.tp =
            U.{2, 4}.disp (τ₂ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₂ ≫ M) →
          (U.{2, 4}.substWk τ₁ M _ rfl ≫ step) ≫ U.{2, 4}.tp =
            U.{2, 4}.disp (τ₁ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₁ ≫ M) := by
        rintro _ _ rfl h; exact h
      exact haux _ _ hsw hstep'')
    (by rw [Category.assoc, (natTmS_embed_tp n hn).trans natTyS_comp_embed.symm, hcomp])).trans ?_
  exact hcongr hsw _ _ _ _ (Category.assoc σ n embed.mapTm).symm _ _

def natRecS3 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (natTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{3, 4}.Ty)
    (z : Γ ⟶ U.{3, 4}.Tm)
    (hz : z ≫ U.{3, 4}.tp = DiscreteU.sec natTyS zeroTmS zeroTmS_tp ≫ M)
    (step : U.{3, 4}.ext M ⟶ U.{3, 4}.Tm)
    (hstep : step ≫ U.{3, 4}.tp =
      U.{3, 4}.disp M ≫
        DiscreteU.substCons (DiscreteU.disp natTyS) natTyS
          (succTmS (DiscreteU.var natTyS) (by rw [UnstructuredUniverse.var_tp, comp_natTyS]))
          (by rw [succTmS_tp, comp_natTyS]) ≫ M)
    (n : Γ ⟶ DiscreteU.Tm) (hn : n ≫ DiscreteU.tp = natTyS) : Γ ⟶ U.{3, 4}.Tm :=
  natRecU_of_eq.{3} natTyS_comp_embed M z (by rw [hz, sec_zeroS_eq]; rfl)
    step (by rw [hstep, substCons_succS_eq]; rfl)
    (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)

lemma natRecS3_tp {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS3 (Γ := Γ) M z hz step hstep n hn ≫ U.{3, 4}.tp = DiscreteU.sec natTyS n hn ≫ M :=
  (natRecU_of_eq_tp.{3} ..).trans (congrArg (· ≫ M) (DiscreteU_sec_eq natTyS n hn).symm)

lemma natRecS3_zero {Γ : Ctx.{4}} (M z hz step hstep) :
    natRecS3 (Γ := Γ) M z hz step hstep zeroTmS zeroTmS_tp = z := by
  dsimp only [natRecS3]
  exact (natRecU_of_eq_congr_n.{3} natTyS_comp_embed M z _ step _ _
    (zeroTm_tp.{3}.trans natTyS_comp_embed.symm) zeroTmS_comp_embed).trans
    (natRecU_of_eq_zero.{3} natTyS_comp_embed M z _ step _)

lemma natRecS3_succ {Γ : Ctx.{4}} (M z hz step hstep n hn) :
    natRecS3 (Γ := Γ) M z hz step hstep (succTmS n hn) (succTmS_tp n hn) =
      U.{3, 4}.substCons (DiscreteU.sec natTyS n hn) M
        (natRecS3 M z hz step hstep n hn) (natRecS3_tp M z hz step hstep n hn) ≫ step := by
  dsimp only [natRecS3]
  refine (natRecU_of_eq_congr_n.{3} natTyS_comp_embed M z _ step _ _
    ((succTm_tp.{3} ..).trans natTyS_comp_embed.symm) (succTmS_comp_embed n hn)).trans ?_
  rw [natRecU_of_eq_succ.{3}]
  congr 1; congr 1; exact (DiscreteU_sec_eq natTyS n hn).symm

lemma comp_natRecS3 {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) (M z hz step hstep n hn hz' hstep' hn') :
    σ ≫ natRecS3 (Γ := Γ) M z hz step hstep n hn =
      natRecS3 (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) ≫ M) (σ ≫ z) hz'
        (U.{3, 4}.substWk (DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ)) M _ rfl ≫ step)
        hstep' (σ ≫ n) hn' := by
  dsimp only [natRecS3]
  have hcomp : σ ≫ (natTyS (Γ := Γ) ≫ embed.mapTy) = natTyS (Γ := Δ) ≫ embed.mapTy := by
    rw [← Category.assoc, comp_natTyS]
  have hsw : U.{0, 4}.substWk σ (natTyS ≫ embed.mapTy) (natTyS ≫ embed.mapTy) hcomp =
      DiscreteU.substWk σ natTyS natTyS (comp_natTyS σ) := (DiscreteU_substWk_eq ..).symm
  have hcongr : ∀ {τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ))}
      (hτ : τ₁ = τ₂) (hz₁ hz₂ hs₁ hs₂)
      {n₁ n₂ : Δ ⟶ U.{0, 4}.Tm} (hneq : n₁ = n₂) (hn₁ hn₂),
      natRecU_of_eq.{3} natTyS_comp_embed (τ₁ ≫ M) (σ ≫ z) hz₁
        (U.{3, 4}.substWk τ₁ M (τ₁ ≫ M) rfl ≫ step) hs₁ n₁ hn₁ =
      natRecU_of_eq.{3} natTyS_comp_embed (τ₂ ≫ M) (σ ≫ z) hz₂
        (U.{3, 4}.substWk τ₂ M (τ₂ ≫ M) rfl ≫ step) hs₂ n₂ hn₂ := by
    rintro τ _ rfl hz₁ hz₂ hs₁ hs₂ n₁ _ rfl hn₁ hn₂; rfl
  refine (comp_natRecU_of_eq.{3} σ natTyS_comp_embed natTyS_comp_embed hcomp
    M z _ step _ (n ≫ embed.mapTm) ((natTmS_embed_tp n hn).trans natTyS_comp_embed.symm)
    (by rw [hz', sec_zeroS_eq, hsw]; rfl)
    (by
      have hstep'' := hstep'
      rw [substCons_succS_eq] at hstep''
      have haux : ∀ (τ₁ τ₂ : DiscreteU.ext (natTyS (Γ := Δ)) ⟶ DiscreteU.ext (natTyS (Γ := Γ)))
          (hτ : τ₁ = τ₂),
          (U.{3, 4}.substWk τ₂ M _ rfl ≫ step) ≫ U.{3, 4}.tp =
            U.{3, 4}.disp (τ₂ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₂ ≫ M) →
          (U.{3, 4}.substWk τ₁ M _ rfl ≫ step) ≫ U.{3, 4}.tp =
            U.{3, 4}.disp (τ₁ ≫ M) ≫
              U.{0, 4}.substCons (U.{0, 4}.disp (natTyS ≫ embed.mapTy)) (natTyS ≫ embed.mapTy)
                (succTm.{3} (U.{0, 4}.var (natTyS ≫ embed.mapTy))
                  (by rw [UnstructuredUniverse.var_tp, natTyS_comp_embed, comp_natTy]))
                (by rw [succTm_tp, natTyS_comp_embed, comp_natTy]) ≫ (τ₁ ≫ M) := by
        rintro _ _ rfl h; exact h
      exact haux _ _ hsw hstep'')
    (by rw [Category.assoc, (natTmS_embed_tp n hn).trans natTyS_comp_embed.symm, hcomp])).trans ?_
  exact hcongr hsw _ _ _ _ (Category.assoc σ n embed.mapTm).symm _ _

instance : uHomSeq.NatSeq where
  nat := natTyS
  comp_nat := comp_natTyS
  zero := zeroTmS
  zero_tp := zeroTmS_tp
  comp_zero := comp_zeroTmS
  succ := succTmS
  succ_tp := succTmS_tp
  comp_succ := comp_succTmS
  natRec
    | 0, _, M, z, hz, step, hstep, n, hn => natRecS0 M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep, n, hn => natRecS1 M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep, n, hn => natRecS2 M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep, n, hn => natRecS3 M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_tp {j} jlen Γ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecS0_tp M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep => natRecS1_tp M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep => natRecS2_tp M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep => natRecS3_tp M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_zero {j} jlen Γ M z hz step hstep := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecS0_zero M z hz step hstep
    | 1, _, M, z, hz, step, hstep => natRecS1_zero M z hz step hstep
    | 2, _, M, z, hz, step, hstep => natRecS2_zero M z hz step hstep
    | 3, _, M, z, hz, step, hstep => natRecS3_zero M z hz step hstep
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  natRec_succ {j} jlen Γ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => natRecS0_succ M z hz step hstep n hn
    | 1, _, M, z, hz, step, hstep => natRecS1_succ M z hz step hstep n hn
    | 2, _, M, z, hz, step, hstep => natRecS2_succ M z hz step hstep n hn
    | 3, _, M, z, hz, step, hstep => natRecS3_succ M z hz step hstep n hn
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  comp_natRec {j} jlen Δ Γ σ M z hz step hstep n hn := match j, jlen, M, z, hz, step, hstep with
    | 0, _, M, z, hz, step, hstep => comp_natRecS0 σ M z hz step hstep n hn _ _ _
    | 1, _, M, z, hz, step, hstep => comp_natRecS1 σ M z hz step hstep n hn _ _ _
    | 2, _, M, z, hz, step, hstep => comp_natRecS2 σ M z hz step hstep n hn _ _ _
    | 3, _, M, z, hz, step, hstep => comp_natRecS3 σ M z hz step hstep n hn _ _ _
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega

end GroupoidModel.SetModel
