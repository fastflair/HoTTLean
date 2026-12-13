module

public import HoTTLean.Groupoids.SetModel
public import HoTTLean.Groupoids.FiniteTypes

/-!
# Finite Types (`Empty`, `Unit`, `Bool`) in `GroupoidModel.SetModel.uHomSeq`

Constructs `FiniteSeq GroupoidModel.SetModel.uHomSeq` by interpreting `Empty`, `Unit`, and `Bool`
as the constant small sets `PEmpty`, `PUnit`, and `Bool` in `DiscreteU`, and delegating
large elimination to `GroupoidModel.FiniteTypes` (lifting level-0 eliminators back along `embed.pb`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory ChosenTerminal
open Model UnstructuredUniverse Functor.Groupoidal GroupoidModel

namespace GroupoidModel.SetModel

open FiniteTypes

/-! ## Constant small sets and constructors in `DiscreteU` -/

def emptyTyS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj PEmpty.{1})

def unitTyS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj PUnit.{1})

def boolTyS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Ty :=
  toCoreAsSmallEquiv.symm ((Functor.const _).obj Bool)

lemma comp_emptyTyS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ emptyTyS (Γ := Γ) = emptyTyS (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ emptyTyS).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm

lemma comp_unitTyS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ unitTyS (Γ := Γ) = unitTyS (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ unitTyS).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm

lemma comp_boolTyS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ boolTyS (Γ := Γ) = boolTyS (Γ := Δ) :=
  toCoreAsSmallEquiv.injective <|
    (toCoreAsSmallEquiv_apply_comp_left σ boolTyS).trans <|
      (congrArg (σ ⋙ ·) (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm

lemma emptyTyS_comp_embed {Γ : Ctx.{4}} :
    emptyTyS (Γ := Γ) ≫ embed.mapTy = emptyTy.{3} (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (emptyTyS (Γ := Γ) ≫ embed.mapTy) =
      toCoreAsSmallEquiv (emptyTyS (Γ := Γ)) ⋙ discreteFunctor := rfl
  have h2 : toCoreAsSmallEquiv (emptyTyS (Γ := Γ)) = (Functor.const _).obj PEmpty.{1} :=
    Equiv.apply_symm_apply _ _
  have h3 : toCoreAsSmallEquiv (emptyTy.{3} (Γ := Γ)) =
      (Functor.const _).obj (Grpd.of (Discrete PEmpty.{1})) :=
    Equiv.apply_symm_apply _ _
  have hconst : (Functor.const ↑Γ).obj PEmpty.{1} ⋙ discreteFunctor =
      (Functor.const ↑Γ).obj (Grpd.of (Discrete PEmpty.{1})) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      simp only [Functor.comp_map, Functor.const_obj_map, discreteFunctor]
      exact CategoryTheory.Functor.ext (fun x => x.as.elim) (fun x _ _ => x.as.elim))
  exact h1.trans ((congrArg (· ⋙ discreteFunctor) h2).trans (hconst.trans h3.symm))

lemma unitTyS_comp_embed {Γ : Ctx.{4}} :
    unitTyS (Γ := Γ) ≫ embed.mapTy = unitTy.{3} (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (unitTyS (Γ := Γ) ≫ embed.mapTy) =
      toCoreAsSmallEquiv (unitTyS (Γ := Γ)) ⋙ discreteFunctor := rfl
  have h2 : toCoreAsSmallEquiv (unitTyS (Γ := Γ)) = (Functor.const _).obj PUnit.{1} :=
    Equiv.apply_symm_apply _ _
  have h3 : toCoreAsSmallEquiv (unitTy.{3} (Γ := Γ)) =
      (Functor.const _).obj (Grpd.of (Discrete PUnit.{1})) :=
    Equiv.apply_symm_apply _ _
  exact h1.trans ((congrArg (· ⋙ discreteFunctor) h2).trans h3.symm)

lemma boolTyS_comp_embed {Γ : Ctx.{4}} :
    boolTyS (Γ := Γ) ≫ embed.mapTy = boolTy.{3} (Γ := Γ) := by
  apply toCoreAsSmallEquiv.injective
  have h1 : toCoreAsSmallEquiv (boolTyS (Γ := Γ) ≫ embed.mapTy) =
      toCoreAsSmallEquiv (boolTyS (Γ := Γ)) ⋙ discreteFunctor := rfl
  have h2 : toCoreAsSmallEquiv (boolTyS (Γ := Γ)) = (Functor.const _).obj Bool :=
    Equiv.apply_symm_apply _ _
  have h3 : toCoreAsSmallEquiv (boolTy.{3} (Γ := Γ)) =
      (Functor.const _).obj (Grpd.of (Discrete Bool)) :=
    Equiv.apply_symm_apply _ _
  have hconst : (Functor.const ↑Γ).obj Bool ⋙ discreteFunctor =
      (Functor.const ↑Γ).obj (Grpd.of (Discrete Bool)) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      simp only [Functor.comp_map, Functor.const_obj_map, discreteFunctor]
      exact CategoryTheory.Functor.ext (fun _ => rfl)
        (fun _ _ _ => (fun (a b : Discrete.Hom _ _) => by cases a; cases b; rfl) _ _))
  exact h1.trans ((congrArg (· ⋙ discreteFunctor) h2).trans (hconst.trans h3.symm))

def starTmS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift starTm.{3} unitTyS (starTm_tp.{3}.trans unitTyS_comp_embed.symm)

def btrueTmS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift btrueTm.{3} boolTyS (btrueTm_tp.{3}.trans boolTyS_comp_embed.symm)

def bfalseTmS {Γ : Ctx.{4}} : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift bfalseTm.{3} boolTyS (bfalseTm_tp.{3}.trans boolTyS_comp_embed.symm)

lemma starTmS_tp {Γ : Ctx.{4}} : starTmS (Γ := Γ) ≫ DiscreteU.tp = unitTyS (Γ := Γ) :=
  embed.pb.lift_snd ..

lemma btrueTmS_tp {Γ : Ctx.{4}} : btrueTmS (Γ := Γ) ≫ DiscreteU.tp = boolTyS (Γ := Γ) :=
  embed.pb.lift_snd ..

lemma bfalseTmS_tp {Γ : Ctx.{4}} : bfalseTmS (Γ := Γ) ≫ DiscreteU.tp = boolTyS (Γ := Γ) :=
  embed.pb.lift_snd ..

lemma starTmS_comp_embed {Γ : Ctx.{4}} :
    starTmS (Γ := Γ) ≫ embed.mapTm = starTm.{3} (Γ := Γ) :=
  embed.pb.lift_fst ..

lemma btrueTmS_comp_embed {Γ : Ctx.{4}} :
    btrueTmS (Γ := Γ) ≫ embed.mapTm = btrueTm.{3} (Γ := Γ) :=
  embed.pb.lift_fst ..

lemma bfalseTmS_comp_embed {Γ : Ctx.{4}} :
    bfalseTmS (Γ := Γ) ≫ embed.mapTm = bfalseTm.{3} (Γ := Γ) :=
  embed.pb.lift_fst ..

lemma comp_starTmS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ starTmS (Γ := Γ) = starTmS (Γ := Δ) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, starTmS_comp_embed, comp_starTm.{3}, starTmS_comp_embed]
  · rw [Category.assoc, starTmS_tp, comp_unitTyS, starTmS_tp]

lemma comp_btrueTmS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ btrueTmS (Γ := Γ) = btrueTmS (Γ := Δ) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, btrueTmS_comp_embed, comp_btrueTm.{3}, btrueTmS_comp_embed]
  · rw [Category.assoc, btrueTmS_tp, comp_boolTyS, btrueTmS_tp]

lemma comp_bfalseTmS {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ bfalseTmS (Γ := Γ) = bfalseTmS (Γ := Δ) := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, bfalseTmS_comp_embed, comp_bfalseTm.{3}, bfalseTmS_comp_embed]
  · rw [Category.assoc, bfalseTmS_tp, comp_boolTyS, bfalseTmS_tp]

lemma eq_starTmS {Γ : Ctx.{4}} (u : Γ ⟶ DiscreteU.Tm)
    (hu : u ≫ DiscreteU.tp = unitTyS) : u = starTmS := by
  apply embed.pb.hom_ext
  · have hu' : (u ≫ embed.mapTm) ≫ U.{0, 4}.tp = unitTy.{3} := by
      rw [Category.assoc, embed.pb.w, ← Category.assoc, hu, unitTyS_comp_embed]
    exact (eq_starTm.{3} (u ≫ embed.mapTm) hu').trans starTmS_comp_embed.symm
  · exact hu.trans starTmS_tp.symm

lemma emptyTmS_embed_tp {Γ : Ctx.{4}} (e : Γ ⟶ DiscreteU.Tm)
    (he : e ≫ DiscreteU.tp = emptyTyS) :
    (e ≫ embed.mapTm) ≫ U.{0, 4}.tp = emptyTy.{3} := by
  rw [Category.assoc, embed.pb.w, ← Category.assoc, he, emptyTyS_comp_embed]

lemma boolTmS_embed_tp {Γ : Ctx.{4}} (b : Γ ⟶ DiscreteU.Tm)
    (hb : b ≫ DiscreteU.tp = boolTyS) :
    (b ≫ embed.mapTm) ≫ U.{0, 4}.tp = boolTy.{3} := by
  rw [Category.assoc, embed.pb.w, ← Category.assoc, hb, boolTyS_comp_embed]

lemma eq_of_emptyTmS {Γ Δ : Ctx.{4}} (e : Γ ⟶ DiscreteU.Tm)
    (he : e ≫ DiscreteU.tp = emptyTyS) (f g : Γ ⟶ Δ) : f = g :=
  eq_of_emptyTm.{3} (e ≫ embed.mapTm) (emptyTmS_embed_tp e he) f g

def emptyRecS0 {Γ : Ctx.{4}} (M : DiscreteU.ext (emptyTyS (Γ := Γ)) ⟶ DiscreteU.Ty)
    (e : Γ ⟶ DiscreteU.Tm) (he : e ≫ DiscreteU.tp = emptyTyS) : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift
    (emptyRecU.{0, 3} (e ≫ embed.mapTm) (emptyTmS_embed_tp e he))
    (DiscreteU.sec emptyTyS e he ≫ M)
    (eq_of_emptyTmS e he _ _)

lemma boolRecS_tp_0 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (boolTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{0, 4}.Ty)
    (t : Γ ⟶ U.{0, 4}.Tm)
    (ht : t ≫ U.{0, 4}.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ U.{0, 4}.Tm)
    (hf : f ≫ U.{0, 4}.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS) :
    boolRecU.{0, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{0, 4}.tp =
      DiscreteU.sec boolTyS b hb ≫ M := by
  have heq : boolTyS (Γ := Γ) ≫ embed.mapTy = boolTy.{3} := boolTyS_comp_embed
  have hsec_true : DiscreteU.sec boolTyS btrueTmS btrueTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) btrueTm.{3} (btrueTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact btrueTmS_comp_embed
  have hsec_false : DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) bfalseTm.{3} (bfalseTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact bfalseTmS_comp_embed
  have hsec_b : DiscreteU.sec boolTyS b hb =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) (b ≫ embed.mapTm)
        ((boolTmS_embed_tp b hb).trans heq.symm) := DiscreteU_sec_eq boolTyS b hb
  have haux : ∀ (B : Γ ⟶ U.{0, 4}.Ty) (hB : B = boolTy.{3})
      (M' : U.{0, 4}.ext B ⟶ U.{0, 4}.Ty)
      (ht' : t ≫ U.{0, 4}.tp = U.{0, 4}.sec B btrueTm.{3} (btrueTm_tp.{3}.trans hB.symm) ≫ M')
      (hf' : f ≫ U.{0, 4}.tp = U.{0, 4}.sec B bfalseTm.{3} (bfalseTm_tp.{3}.trans hB.symm) ≫ M'),
      boolRecU.{0, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{0, 4}.tp =
        U.{0, 4}.sec B (b ≫ embed.mapTm) ((boolTmS_embed_tp b hb).trans hB.symm) ≫ M' := by
    rintro _ rfl M' ht' hf'
    exact boolRecU_tp.{0, 3} M' t ht' f hf' (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
  rw [hsec_true] at ht; rw [hsec_false] at hf; rw [hsec_b]
  exact haux (boolTyS ≫ embed.mapTy) heq M ht hf

lemma boolRecS_tp_1 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (boolTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{1, 4}.Ty)
    (t : Γ ⟶ U.{1, 4}.Tm)
    (ht : t ≫ U.{1, 4}.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ U.{1, 4}.Tm)
    (hf : f ≫ U.{1, 4}.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS) :
    boolRecU.{1, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{1, 4}.tp =
      DiscreteU.sec boolTyS b hb ≫ M := by
  have heq : boolTyS (Γ := Γ) ≫ embed.mapTy = boolTy.{3} := boolTyS_comp_embed
  have hsec_true : DiscreteU.sec boolTyS btrueTmS btrueTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) btrueTm.{3} (btrueTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact btrueTmS_comp_embed
  have hsec_false : DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) bfalseTm.{3} (bfalseTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact bfalseTmS_comp_embed
  have hsec_b : DiscreteU.sec boolTyS b hb =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) (b ≫ embed.mapTm)
        ((boolTmS_embed_tp b hb).trans heq.symm) := DiscreteU_sec_eq boolTyS b hb
  have haux : ∀ (B : Γ ⟶ U.{0, 4}.Ty) (hB : B = boolTy.{3})
      (M' : U.{0, 4}.ext B ⟶ U.{1, 4}.Ty)
      (ht' : t ≫ U.{1, 4}.tp = U.{0, 4}.sec B btrueTm.{3} (btrueTm_tp.{3}.trans hB.symm) ≫ M')
      (hf' : f ≫ U.{1, 4}.tp = U.{0, 4}.sec B bfalseTm.{3} (bfalseTm_tp.{3}.trans hB.symm) ≫ M'),
      boolRecU.{1, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{1, 4}.tp =
        U.{0, 4}.sec B (b ≫ embed.mapTm) ((boolTmS_embed_tp b hb).trans hB.symm) ≫ M' := by
    rintro _ rfl M' ht' hf'
    exact boolRecU_tp.{1, 3} M' t ht' f hf' (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
  rw [hsec_true] at ht; rw [hsec_false] at hf; rw [hsec_b]
  exact haux (boolTyS ≫ embed.mapTy) heq M ht hf

lemma boolRecS_tp_2 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (boolTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{2, 4}.Ty)
    (t : Γ ⟶ U.{2, 4}.Tm)
    (ht : t ≫ U.{2, 4}.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ U.{2, 4}.Tm)
    (hf : f ≫ U.{2, 4}.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS) :
    boolRecU.{2, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{2, 4}.tp =
      DiscreteU.sec boolTyS b hb ≫ M := by
  have heq : boolTyS (Γ := Γ) ≫ embed.mapTy = boolTy.{3} := boolTyS_comp_embed
  have hsec_true : DiscreteU.sec boolTyS btrueTmS btrueTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) btrueTm.{3} (btrueTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact btrueTmS_comp_embed
  have hsec_false : DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) bfalseTm.{3} (bfalseTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact bfalseTmS_comp_embed
  have hsec_b : DiscreteU.sec boolTyS b hb =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) (b ≫ embed.mapTm)
        ((boolTmS_embed_tp b hb).trans heq.symm) := DiscreteU_sec_eq boolTyS b hb
  have haux : ∀ (B : Γ ⟶ U.{0, 4}.Ty) (hB : B = boolTy.{3})
      (M' : U.{0, 4}.ext B ⟶ U.{2, 4}.Ty)
      (ht' : t ≫ U.{2, 4}.tp = U.{0, 4}.sec B btrueTm.{3} (btrueTm_tp.{3}.trans hB.symm) ≫ M')
      (hf' : f ≫ U.{2, 4}.tp = U.{0, 4}.sec B bfalseTm.{3} (bfalseTm_tp.{3}.trans hB.symm) ≫ M'),
      boolRecU.{2, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{2, 4}.tp =
        U.{0, 4}.sec B (b ≫ embed.mapTm) ((boolTmS_embed_tp b hb).trans hB.symm) ≫ M' := by
    rintro _ rfl M' ht' hf'
    exact boolRecU_tp.{2, 3} M' t ht' f hf' (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
  rw [hsec_true] at ht; rw [hsec_false] at hf; rw [hsec_b]
  exact haux (boolTyS ≫ embed.mapTy) heq M ht hf

lemma boolRecS_tp_3 {Γ : Ctx.{4}}
    (M : U.{0, 4}.ext (boolTyS (Γ := Γ) ≫ embed.mapTy) ⟶ U.{3, 4}.Ty)
    (t : Γ ⟶ U.{3, 4}.Tm)
    (ht : t ≫ U.{3, 4}.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ U.{3, 4}.Tm)
    (hf : f ≫ U.{3, 4}.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS) :
    boolRecU.{3, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{3, 4}.tp =
      DiscreteU.sec boolTyS b hb ≫ M := by
  have heq : boolTyS (Γ := Γ) ≫ embed.mapTy = boolTy.{3} := boolTyS_comp_embed
  have hsec_true : DiscreteU.sec boolTyS btrueTmS btrueTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) btrueTm.{3} (btrueTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact btrueTmS_comp_embed
  have hsec_false : DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) bfalseTm.{3} (bfalseTm_tp.{3}.trans heq.symm) := by
    rw [DiscreteU_sec_eq]; congr 1; exact bfalseTmS_comp_embed
  have hsec_b : DiscreteU.sec boolTyS b hb =
      U.{0, 4}.sec (boolTyS ≫ embed.mapTy) (b ≫ embed.mapTm)
        ((boolTmS_embed_tp b hb).trans heq.symm) := DiscreteU_sec_eq boolTyS b hb
  have haux : ∀ (B : Γ ⟶ U.{0, 4}.Ty) (hB : B = boolTy.{3})
      (M' : U.{0, 4}.ext B ⟶ U.{3, 4}.Ty)
      (ht' : t ≫ U.{3, 4}.tp = U.{0, 4}.sec B btrueTm.{3} (btrueTm_tp.{3}.trans hB.symm) ≫ M')
      (hf' : f ≫ U.{3, 4}.tp = U.{0, 4}.sec B bfalseTm.{3} (bfalseTm_tp.{3}.trans hB.symm) ≫ M'),
      boolRecU.{3, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) ≫ U.{3, 4}.tp =
        U.{0, 4}.sec B (b ≫ embed.mapTm) ((boolTmS_embed_tp b hb).trans hB.symm) ≫ M' := by
    rintro _ rfl M' ht' hf'
    exact boolRecU_tp.{3, 3} M' t ht' f hf' (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
  rw [hsec_true] at ht; rw [hsec_false] at hf; rw [hsec_b]
  exact haux (boolTyS ≫ embed.mapTy) heq M ht hf

def boolRecS0 {Γ : Ctx.{4}} (M : DiscreteU.ext (boolTyS (Γ := Γ)) ⟶ DiscreteU.Ty)
    (t : Γ ⟶ DiscreteU.Tm)
    (ht : t ≫ DiscreteU.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS) : Γ ⟶ DiscreteU.Tm :=
  embed.pb.lift
    (boolRecU.{0, 3} (t ≫ embed.mapTm) (f ≫ embed.mapTm) (b ≫ embed.mapTm) (boolTmS_embed_tp b hb))
    (DiscreteU.sec boolTyS b hb ≫ M)
    (by
      have ht' : (t ≫ embed.mapTm) ≫ U.{0, 4}.tp =
          DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ (M ≫ embed.mapTy) := by
        rw [Category.assoc, embed.pb.w, ← Category.assoc, ht, Category.assoc]
      have hf' : (f ≫ embed.mapTm) ≫ U.{0, 4}.tp =
          DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ (M ≫ embed.mapTy) := by
        rw [Category.assoc, embed.pb.w, ← Category.assoc, hf, Category.assoc]
      exact (boolRecS_tp_0 (M ≫ embed.mapTy) (t ≫ embed.mapTm) ht'
        (f ≫ embed.mapTm) hf' b hb).trans (Category.assoc ..).symm)

lemma comp_boolRecS0 {Δ Γ : Ctx.{4}} (σ : Δ ⟶ Γ)
    (M : DiscreteU.ext (boolTyS (Γ := Γ)) ⟶ DiscreteU.Ty)
    (t : Γ ⟶ DiscreteU.Tm)
    (ht : t ≫ DiscreteU.tp = DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫ M)
    (f : Γ ⟶ DiscreteU.Tm)
    (hf : f ≫ DiscreteU.tp = DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫ M)
    (b : Γ ⟶ DiscreteU.Tm) (hb : b ≫ DiscreteU.tp = boolTyS)
    (ht' : (σ ≫ t) ≫ DiscreteU.tp =
      DiscreteU.sec boolTyS btrueTmS btrueTmS_tp ≫
        (DiscreteU.substWk σ boolTyS boolTyS (comp_boolTyS σ) ≫ M))
    (hf' : (σ ≫ f) ≫ DiscreteU.tp =
      DiscreteU.sec boolTyS bfalseTmS bfalseTmS_tp ≫
        (DiscreteU.substWk σ boolTyS boolTyS (comp_boolTyS σ) ≫ M))
    (hb' : (σ ≫ b) ≫ DiscreteU.tp = boolTyS) :
    σ ≫ boolRecS0 M t ht f hf b hb =
      boolRecS0 (DiscreteU.substWk σ boolTyS boolTyS (comp_boolTyS σ) ≫ M)
        (σ ≫ t) ht' (σ ≫ f) hf' (σ ≫ b) hb' := by
  apply embed.pb.hom_ext
  · rw [Category.assoc, boolRecS0, embed.pb.lift_fst, boolRecS0, embed.pb.lift_fst]
    have haux : ∀ (t' f' b' : Δ ⟶ U.{0, 4}.Tm) (hb'' : b' ≫ U.{0, 4}.tp = boolTy.{3}),
        σ ≫ (t ≫ embed.mapTm) = t' → σ ≫ (f ≫ embed.mapTm) = f' →
        σ ≫ (b ≫ embed.mapTm) = b' →
        σ ≫ boolRecU.{0, 3} (t ≫ embed.mapTm) (f ≫ embed.mapTm) (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) =
          boolRecU.{0, 3} t' f' b' hb'' := by
      rintro _ _ _ _ rfl rfl rfl
      exact comp_boolRecU.{0, 3} σ (t ≫ embed.mapTm) (f ≫ embed.mapTm)
        (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
    exact haux _ _ _ _ (Category.assoc σ t embed.mapTm).symm
      (Category.assoc σ f embed.mapTm).symm (Category.assoc σ b embed.mapTm).symm
  · rw [Category.assoc, boolRecS0, embed.pb.lift_snd, boolRecS0, embed.pb.lift_snd,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ M) (DiscreteU.comp_sec σ boolTyS boolTyS (comp_boolTyS σ) b hb)

instance : uHomSeq.FiniteSeq where
  empty := emptyTyS
  comp_empty := comp_emptyTyS
  emptyRec
    | 0, _, M, e, he => emptyRecS0 M e he
    | 1, _, _, e, he => emptyRecU.{1, 3} (e ≫ embed.mapTm) (emptyTmS_embed_tp e he)
    | 2, _, _, e, he => emptyRecU.{2, 3} (e ≫ embed.mapTm) (emptyTmS_embed_tp e he)
    | 3, _, _, e, he => emptyRecU.{3, 3} (e ≫ embed.mapTm) (emptyTmS_embed_tp e he)
    | _ + 4, jlen, _, _, _ => by simp [uHomSeq] at jlen; omega
  emptyRec_tp {j} jlen Γ M e he := match j, jlen, M with
    | 0, _, _ => eq_of_emptyTmS e he _ _
    | 1, _, _ => eq_of_emptyTmS e he _ _
    | 2, _, _ => eq_of_emptyTmS e he _ _
    | 3, _, _ => eq_of_emptyTmS e he _ _
    | _ + 4, jlen, _ => by simp [uHomSeq] at jlen; omega
  comp_emptyRec {j} jlen Δ Γ σ M e he := match j, jlen, M with
    | 0, _, _ => eq_of_emptyTmS (σ ≫ e) ((Category.assoc σ e DiscreteU.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTyS σ))) _ _
    | 1, _, _ => eq_of_emptyTmS (σ ≫ e) ((Category.assoc σ e DiscreteU.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTyS σ))) _ _
    | 2, _, _ => eq_of_emptyTmS (σ ≫ e) ((Category.assoc σ e DiscreteU.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTyS σ))) _ _
    | 3, _, _ => eq_of_emptyTmS (σ ≫ e) ((Category.assoc σ e DiscreteU.tp).trans ((congrArg (σ ≫ ·) he).trans (comp_emptyTyS σ))) _ _
    | _ + 4, jlen, _ => by simp [uHomSeq] at jlen; omega

  unit := unitTyS
  comp_unit := comp_unitTyS
  star := starTmS
  star_tp := starTmS_tp
  comp_star := comp_starTmS
  unitRec
    | _, _, _, r, _, _, _ => r
  unitRec_tp {j} jlen Γ M r hr u hu := by
    have h := eq_starTmS u hu
    subst h
    exact hr
  unitRec_star _ _ _ := rfl
  comp_unitRec _ _ _ _ _ _ := rfl

  bool := boolTyS
  comp_bool := comp_boolTyS
  btrue := btrueTmS
  btrue_tp := btrueTmS_tp
  comp_btrue := comp_btrueTmS
  bfalse := bfalseTmS
  bfalse_tp := bfalseTmS_tp
  comp_bfalse := comp_bfalseTmS
  boolRec
    | 0, _, M, t, ht, f, hf, b, hb => boolRecS0 M t ht f hf b hb
    | 1, _, _, t, _, f, _, b, hb => boolRecU.{1, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
    | 2, _, _, t, _, f, _, b, hb => boolRecU.{2, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
    | 3, _, _, t, _, f, _, b, hb => boolRecU.{3, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
    | _ + 4, jlen, _, _, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_tp {j} jlen Γ M t ht f hf b hb := match j, jlen, M, t, ht, f, hf with
    | 0, _, M, t, ht, f, hf => embed.pb.lift_snd ..
    | 1, _, M, t, ht, f, hf => boolRecS_tp_1 M t ht f hf b hb
    | 2, _, M, t, ht, f, hf => boolRecS_tp_2 M t ht f hf b hb
    | 3, _, M, t, ht, f, hf => boolRecS_tp_3 M t ht f hf b hb
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_btrue {j} jlen Γ M t ht f hf := match j, jlen, M, t, ht, f, hf with
    | 0, _, M, t, ht, f, hf => by
      apply embed.pb.hom_ext
      · change boolRecS0 M t ht f hf btrueTmS btrueTmS_tp ≫ embed.mapTm = t ≫ embed.mapTm
        dsimp only [boolRecS0]
        rw [embed.pb.lift_fst]
        have h : btrueTmS (Γ := Γ) ≫ embed.mapTm = btrueTm.{3} := btrueTmS_comp_embed
        have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
            (heq : b' = btrueTm.{3}),
            boolRecU.{0, 3} (t ≫ embed.mapTm) (f ≫ embed.mapTm) b' hb' = t ≫ embed.mapTm := by
          rintro _ _ rfl; exact boolRecU_btrue.{0, 3} _ _
        exact haux _ _ h
      · exact (embed.pb.lift_snd ..).trans ht.symm
    | 1, _, _, t, _, f, _ => by
      have h : btrueTmS (Γ := Γ) ≫ embed.mapTm = btrueTm.{3} := btrueTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = btrueTm.{3}), boolRecU.{1, 3} t f b' hb' = t := by
        rintro _ _ rfl; exact boolRecU_btrue.{1, 3} _ _
      exact haux _ _ h
    | 2, _, _, t, _, f, _ => by
      have h : btrueTmS (Γ := Γ) ≫ embed.mapTm = btrueTm.{3} := btrueTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = btrueTm.{3}), boolRecU.{2, 3} t f b' hb' = t := by
        rintro _ _ rfl; exact boolRecU_btrue.{2, 3} _ _
      exact haux _ _ h
    | 3, _, _, t, _, f, _ => by
      have h : btrueTmS (Γ := Γ) ≫ embed.mapTm = btrueTm.{3} := btrueTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = btrueTm.{3}), boolRecU.{3, 3} t f b' hb' = t := by
        rintro _ _ rfl; exact boolRecU_btrue.{3, 3} _ _
      exact haux _ _ h
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  boolRec_bfalse {j} jlen Γ M t ht f hf := match j, jlen, M, t, ht, f, hf with
    | 0, _, M, t, ht, f, hf => by
      apply embed.pb.hom_ext
      · change boolRecS0 M t ht f hf bfalseTmS bfalseTmS_tp ≫ embed.mapTm = f ≫ embed.mapTm
        dsimp only [boolRecS0]
        rw [embed.pb.lift_fst]
        have h : bfalseTmS (Γ := Γ) ≫ embed.mapTm = bfalseTm.{3} := bfalseTmS_comp_embed
        have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
            (heq : b' = bfalseTm.{3}),
            boolRecU.{0, 3} (t ≫ embed.mapTm) (f ≫ embed.mapTm) b' hb' = f ≫ embed.mapTm := by
          rintro _ _ rfl; exact boolRecU_bfalse.{0, 3} _ _
        exact haux _ _ h
      · exact (embed.pb.lift_snd ..).trans hf.symm
    | 1, _, _, t, _, f, _ => by
      have h : bfalseTmS (Γ := Γ) ≫ embed.mapTm = bfalseTm.{3} := bfalseTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = bfalseTm.{3}), boolRecU.{1, 3} t f b' hb' = f := by
        rintro _ _ rfl; exact boolRecU_bfalse.{1, 3} _ _
      exact haux _ _ h
    | 2, _, _, t, _, f, _ => by
      have h : bfalseTmS (Γ := Γ) ≫ embed.mapTm = bfalseTm.{3} := bfalseTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = bfalseTm.{3}), boolRecU.{2, 3} t f b' hb' = f := by
        rintro _ _ rfl; exact boolRecU_bfalse.{2, 3} _ _
      exact haux _ _ h
    | 3, _, _, t, _, f, _ => by
      have h : bfalseTmS (Γ := Γ) ≫ embed.mapTm = bfalseTm.{3} := bfalseTmS_comp_embed
      have haux : ∀ (b' : Γ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3})
          (heq : b' = bfalseTm.{3}), boolRecU.{3, 3} t f b' hb' = f := by
        rintro _ _ rfl; exact boolRecU_bfalse.{3, 3} _ _
      exact haux _ _ h
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega
  comp_boolRec {j} jlen Δ Γ σ M t ht f hf b hb := match j, jlen, M, t, ht, f, hf with
    | 0, _, M, t, ht, f, hf => comp_boolRecS0 σ M t ht f hf b hb _ _ _
    | 1, _, _, t, _, f, _ => by
      have haux : ∀ (b' : Δ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3}),
          σ ≫ (b ≫ embed.mapTm) = b' →
          σ ≫ boolRecU.{1, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) =
            boolRecU.{1, 3} (σ ≫ t) (σ ≫ f) b' hb' := by
        rintro _ _ rfl; exact comp_boolRecU.{1, 3} σ t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
      exact haux _ _ (Category.assoc σ b embed.mapTm).symm
    | 2, _, _, t, _, f, _ => by
      have haux : ∀ (b' : Δ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3}),
          σ ≫ (b ≫ embed.mapTm) = b' →
          σ ≫ boolRecU.{2, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) =
            boolRecU.{2, 3} (σ ≫ t) (σ ≫ f) b' hb' := by
        rintro _ _ rfl; exact comp_boolRecU.{2, 3} σ t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
      exact haux _ _ (Category.assoc σ b embed.mapTm).symm
    | 3, _, _, t, _, f, _ => by
      have haux : ∀ (b' : Δ ⟶ U.{0, 4}.Tm) (hb' : b' ≫ U.{0, 4}.tp = boolTy.{3}),
          σ ≫ (b ≫ embed.mapTm) = b' →
          σ ≫ boolRecU.{3, 3} t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb) =
            boolRecU.{3, 3} (σ ≫ t) (σ ≫ f) b' hb' := by
        rintro _ _ rfl; exact comp_boolRecU.{3, 3} σ t f (b ≫ embed.mapTm) (boolTmS_embed_tp b hb)
      exact haux _ _ (Category.assoc σ b embed.mapTm).symm
    | _ + 4, jlen, _, _, _, _, _ => by simp [uHomSeq] at jlen; omega

end GroupoidModel.SetModel
