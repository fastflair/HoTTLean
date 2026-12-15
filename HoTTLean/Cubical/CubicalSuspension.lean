module

public import HoTTLean.Cubical.CubicalCircle

/-!
# Cubical Suspension (`cubicalSusp`) and 2-Sphere (`cubicalS2`) HITs

Constructs the genuine Kan-fibrant cubical suspension `cubicalSusp A : FibFam.{0} CubeCat.zero`
of any closed presheaf `A : HSFam.{0} CubeCat.zero` via universal CCHM fibrant replacement
(`fibReplFam`):

1. `SuspPre A : HSFam.{0} CubeCat.zero` — presheaf suspension with point constructors
   `north`, `south` and path constructor `merid a r` (`merid a ⊥ = north`, `merid a ⊤ = south`).
2. `cubicalSusp A : FibFam.{0} CubeCat.zero := fibReplFam (SuspPre A)` — Kan-fibrant
   suspension at universe level `0`, with:
   - `cubicalSuspNorth`, `cubicalSuspSouth`, `cubicalSuspMerid` (plus `cubicalSuspMerid_bot`,
     `cubicalSuspMerid_top`, `cubicalSuspMeridPath`, `cubicalSuspMeridSwan`),
   - Universe-polymorphic non-dependent eliminator `cubicalSuspRec` into any `Y : FibFam.{u} K`
     with strict β-rules `cubicalSuspRec_north`, `cubicalSuspRec_south`, `cubicalSuspRec_merid`.
3. **`cubicalS2 : FibFam.{0} CubeCat.zero := cubicalSusp cubicalS1.fam`** — the Kan-fibrant
   cubical 2-sphere $S^2 = \Sigma S^1$, a genuine 2-dimensional higher inductive type with
   non-trivial 2-cell `cubicalS2Surface` (invisible to 1-truncated models such as `GroupoidModel`
   and `SetModel`).

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

namespace Cubical

open CategoryTheory

universe u

/-! ## 1. Presheaf Suspension `SuspPre A` -/

/-- Raw generators of the presheaf suspension of `A : HSFam.{0} CubeCat.zero` at cube `J`. -/
inductive SuspRaw (A : HSFam.{0} CubeCat.zero) (J : CubeCat) : Type 0
  | north : SuspRaw A J
  | south : SuspRaw A J
  | merid (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) : SuspRaw A J

/-- Endpoint identifications `merid a ⊥ = north` and `merid a ⊤ = south`. -/
inductive SuspRel (A : HSFam.{0} CubeCat.zero) (J : CubeCat) :
    SuspRaw A J → SuspRaw A J → Prop
  | merid_bot (a : A.fiber (CubeCat.toZero J)) : SuspRel A J (.merid a FreeDM.bot) .north
  | merid_top (a : A.fiber (CubeCat.toZero J)) : SuspRel A J (.merid a FreeDM.top) .south

/-- Restriction on `SuspRaw A`. -/
def SuspRaw.restr {A : HSFam.{0} CubeCat.zero} {K J : CubeCat} (σ : K ⟶ J) :
    SuspRaw A J → SuspRaw A K
  | .north => .north
  | .south => .south
  | .merid a r =>
      .merid (cast (congrArg A.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero J) (CubeCat.toZero K)))
        (A.restr σ (CubeCat.toZero J) a)) (FreeDM.subst σ r)

/-- The presheaf suspension `SuspPre A : HSFam.{0} CubeCat.zero`. -/
def SuspPre (A : HSFam.{0} CubeCat.zero) : HSFam.{0} CubeCat.zero where
  fiber {J} _ := Quot (SuspRel A J)
  restr {K J} σ _ := Quot.lift (fun x => Quot.mk (SuspRel A K) (SuspRaw.restr σ x)) (by
    intro x y h
    cases h with
    | merid_bot a => exact Quot.sound (SuspRel.merid_bot _)
    | merid_top a => exact Quot.sound (SuspRel.merid_top _))
  restr_id {J} _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | north => rfl
      | south => rfl
      | merid a t =>
        change Quot.mk (SuspRel A J) (.merid _ (FreeDM.subst (𝟙 J) t)) =
          Quot.mk (SuspRel A J) (.merid a t)
        have ha : cast (congrArg A.fiber (cubeCat_toZero_eq (𝟙 J ≫ CubeCat.toZero J) (CubeCat.toZero J)))
            (A.restr (𝟙 J) (CubeCat.toZero J) a) = a := by
          apply eq_of_heq
          exact (cast_heq _ _).trans (heq_of_eq (A.restr_id (CubeCat.toZero J) a))
        rw [ha]
        exact congrArg (fun x => Quot.mk (SuspRel A J) (.merid a x)) (FreeDM.subst_id t)
  restr_comp {L K J} h σ _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | north => rfl
      | south => rfl
      | merid a t =>
        change Quot.mk (SuspRel A L) (.merid _ (FreeDM.subst (h ≫ σ) t)) =
          Quot.mk (SuspRel A L) (.merid _ (FreeDM.subst h (FreeDM.subst σ t)))
        have ha : cast (congrArg A.fiber (cubeCat_toZero_eq ((h ≫ σ) ≫ CubeCat.toZero J) (CubeCat.toZero L)))
              (A.restr (h ≫ σ) (CubeCat.toZero J) a) =
            cast (congrArg A.fiber (cubeCat_toZero_eq (h ≫ CubeCat.toZero K) (CubeCat.toZero L)))
              (A.restr h (CubeCat.toZero K)
                (cast (congrArg A.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero J) (CubeCat.toZero K)))
                  (A.restr σ (CubeCat.toZero J) a))) := by
          apply eq_of_heq
          refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          refine (heq_of_eq (A.restr_comp h σ (CubeCat.toZero J) a)).trans ?_
          have hcast : ∀ (g₁ g₂ : K ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : A.fiber g₁),
              HEq (A.restr h g₁ y) (A.restr h g₂ (cast (congrArg A.fiber hg) y)) := by
            rintro _ _ rfl _; rfl
          exact hcast _ _ (cubeCat_toZero_eq _ _) _
        rw [ha]
        exact congrArg (fun x => Quot.mk (SuspRel A L) (.merid _ x)) (FreeDM.subst_comp h σ t)

/-! ## 2. Kan-Fibrant Suspension `cubicalSusp A` & Constructors -/

/-- The Kan-fibrant cubical suspension `cubicalSusp A : FibFam.{0} CubeCat.zero`. -/
def cubicalSusp (A : HSFam.{0} CubeCat.zero) : FibFam.{0} CubeCat.zero :=
  fibReplFam (SuspPre A)

/-- North pole of `cubicalSusp A`. -/
def cubicalSuspNorth {A : HSFam.{0} CubeCat.zero} {J : CubeCat} {f : J ⟶ CubeCat.zero} :
    (cubicalSusp A).fam.fiber f :=
  fibReplEta (SuspPre A) f (Quot.mk _ .north)

/-- South pole of `cubicalSusp A`. -/
def cubicalSuspSouth {A : HSFam.{0} CubeCat.zero} {J : CubeCat} {f : J ⟶ CubeCat.zero} :
    (cubicalSusp A).fam.fiber f :=
  fibReplEta (SuspPre A) f (Quot.mk _ .south)

/-- Meridian path point `merid a r` of `cubicalSusp A`. -/
def cubicalSuspMerid {A : HSFam.{0} CubeCat.zero} {J : CubeCat} {f : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) :
    (cubicalSusp A).fam.fiber f :=
  fibReplEta (SuspPre A) f (Quot.mk _ (.merid a r))

theorem cubicalSuspNorth_restr {A : HSFam.{0} CubeCat.zero} {K J : CubeCat}
    (σ : K ⟶ J) (f : J ⟶ CubeCat.zero) :
    (cubicalSusp A).fam.restr σ f (cubicalSuspNorth (A := A) (f := f)) =
      cubicalSuspNorth (A := A) (f := σ ≫ f) :=
  fibReplEta_restr (SuspPre A) σ f (Quot.mk _ .north)

theorem cubicalSuspSouth_restr {A : HSFam.{0} CubeCat.zero} {K J : CubeCat}
    (σ : K ⟶ J) (f : J ⟶ CubeCat.zero) :
    (cubicalSusp A).fam.restr σ f (cubicalSuspSouth (A := A) (f := f)) =
      cubicalSuspSouth (A := A) (f := σ ≫ f) :=
  fibReplEta_restr (SuspPre A) σ f (Quot.mk _ .south)

theorem cubicalSuspMerid_restr {A : HSFam.{0} CubeCat.zero} {K J : CubeCat}
    (σ : K ⟶ J) (f : J ⟶ CubeCat.zero) (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) :
    (cubicalSusp A).fam.restr σ f (cubicalSuspMerid (A := A) (f := f) a r) =
      cubicalSuspMerid (A := A) (f := σ ≫ f)
        (cast (congrArg A.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero J) (CubeCat.toZero K)))
          (A.restr σ (CubeCat.toZero J) a))
        (FreeDM.subst σ r) :=
  fibReplEta_restr (SuspPre A) σ f (Quot.mk _ (.merid a r))

theorem cubicalSuspMerid_bot {A : HSFam.{0} CubeCat.zero} {J : CubeCat} {f : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) :
    cubicalSuspMerid (A := A) (f := f) a FreeDM.bot = cubicalSuspNorth (A := A) (f := f) :=
  congrArg (fibReplEta (SuspPre A) f) (Quot.sound (SuspRel.merid_bot a))

theorem cubicalSuspMerid_top {A : HSFam.{0} CubeCat.zero} {J : CubeCat} {f : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) :
    cubicalSuspMerid (A := A) (f := f) a FreeDM.top = cubicalSuspSouth (A := A) (f := f) :=
  congrArg (fibReplEta (SuspPre A) f) (Quot.sound (SuspRel.merid_top a))

/-- For any point `a : A.fiber (CubeCat.toZero J)`, `merid a` is a cubical path from
    `north` to `south` in `cubicalSusp A`! -/
def cubicalSuspMeridPath {A : HSFam.{0} CubeCat.zero} {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) :
    (pshPathFam (cubicalSusp A).fam
      (cubicalSuspNorth (A := A) (f := 𝟙 CubeCat.zero))
      (cubicalSuspSouth (A := A) (f := 𝟙 CubeCat.zero))).fiber f :=
  ⟨cubicalSuspMerid (A := A) (f := CubeCat.wk J ≫ f)
      (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr (CubeCat.wk J) (CubeCat.toZero J) a))
      (CubeCat.snd J CubeCat.one 0),
    ⟨by
      rw [cubicalSuspMerid_restr]
      have h0 : FreeDM.subst (CubeCat.face0 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.bot :=
        congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
      rw [h0, cubicalSuspMerid_bot, cubicalSuspNorth_restr]
      have hc : ∀ (u₁ u₂ : J ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspNorth (A := A) (f := u₁)) (cubicalSuspNorth (A := A) (f := u₂)) := by
        rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _),
    by
      rw [cubicalSuspMerid_restr]
      have h1 : FreeDM.subst (CubeCat.face1 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
      rw [h1, cubicalSuspMerid_top, cubicalSuspSouth_restr]
      have hc : ∀ (u₁ u₂ : J ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspSouth (A := A) (f := u₁)) (cubicalSuspSouth (A := A) (f := u₂)) := by
        rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩

/-- `merid a` as a `SwanIdElem` from `north` to `south`! -/
def cubicalSuspMeridSwan {A : HSFam.{0} CubeCat.zero} {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) :
    SwanIdElem (cubicalSusp A).fam
      (cubicalSuspNorth (A := A) (f := 𝟙 CubeCat.zero))
      (cubicalSuspSouth (A := A) (f := 𝟙 CubeCat.zero)) f :=
  ⟨(cubicalSuspMeridPath f a, Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

/-! ## 3. Universe-Polymorphic Eliminator `cubicalSuspRec` -/

/-- Universe-polymorphic non-dependent eliminator for `cubicalSusp A` into ANY `Y : FibFam.{u} K`
    (any context `K`, any universe `u`, including `fibU` at `u = 1`).
    Takes poles `n, s : Y.fam.fiber (𝟙 K)` and a natural family of meridians `m g a` in
    `(pshPathFam Y.fam n s).fiber g` indexed by `g : L ⟶ K` and `a : A.fiber (CubeCat.toZero L)`. -/
def cubicalSuspRec {A : HSFam.{0} CubeCat.zero} {K : CubeCat} (Y : FibFam.{u} K)
    (n s : Y.fam.fiber (𝟙 K))
    (m : ∀ {L : CubeCat} (g : L ⟶ K), A.fiber (CubeCat.toZero L) → (pshPathFam Y.fam n s).fiber g)
    (hm : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ K) (a : A.fiber (CubeCat.toZero L)),
      Y.fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) (m g a).1 =
        cast (congrArg Y.fam.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc] :
            cubeLift σ ≫ CubeCat.wk L ≫ g = CubeCat.wk M ≫ σ ≫ g).symm)
          (m (σ ≫ g) (cast (congrArg A.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero L) (CubeCat.toZero M)))
            (A.restr σ (CubeCat.toZero L) a))).1)
    {J : CubeCat} (f : J ⟶ K) (x : (cubicalSusp A).fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.fiber f :=
  let η : ∀ {L : CubeCat} (g : L ⟶ K), (SuspPre A).fiber (g ≫ CubeCat.toZero K) → Y.fam.fiber g :=
    fun {L} g => Quot.lift (fun r => match r with
      | .north => cast (congrArg Y.fam.fiber (Category.comp_id g)) (Y.fam.restr g (𝟙 K) n)
      | .south => cast (congrArg Y.fam.fiber (Category.comp_id g)) (Y.fam.restr g (𝟙 K) s)
      | .merid a t =>
          cast (congrArg Y.fam.fiber (by
            change CubeCat.pair (𝟙 L) (dmToOne t) ≫ CubeCat.fst L CubeCat.one ≫ g = g
            rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp]))
            (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) (CubeCat.wk L ≫ g) (m g a).1)) (by
      intro r₁ r₂ hr
      cases hr with
      | merid_bot a =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hpair : CubeCat.pair (𝟙 L) (dmToOne FreeDM.bot) = CubeCat.face0 L := by
          simpa [Category.id_comp] using pair_dmToOne_bot (𝟙 L)
        exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ g) (m g a).1).trans (m g a).2.1
      | merid_top a =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hpair : CubeCat.pair (𝟙 L) (dmToOne FreeDM.top) = CubeCat.face1 L := by
          simpa [Category.id_comp] using pair_dmToOne_top (𝟙 L)
        exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ g) (m g a).1).trans (m g a).2.2)
  let hη : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ K) (r : (SuspPre A).fiber (g ≫ CubeCat.toZero K)),
      Y.fam.restr σ g (η g r) = η (σ ≫ g) ((SuspPre A).restr σ (g ≫ CubeCat.toZero K) r) := by
    intro M L σ g r
    induction r using Quot.ind with
    | _ r =>
      cases r with
      | north =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (Category.comp_id g) _).trans ?_
        exact (heq_of_eq (Y.fam.restr_comp σ g (𝟙 K) n).symm).trans (cast_heq _ _).symm
      | south =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (Category.comp_id g) _).trans ?_
        exact (heq_of_eq (Y.fam.restr_comp σ g (𝟙 K) s).symm).trans (cast_heq _ _).symm
      | merid a t =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (by
          change CubeCat.pair (𝟙 L) (dmToOne t) ≫ CubeCat.fst L CubeCat.one ≫ g = g
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp]) _).trans ?_
        refine (heq_of_eq (Y.fam.restr_comp σ (CubeCat.pair (𝟙 L) (dmToOne t)) (CubeCat.wk L ≫ g) (m g a).1).symm).trans ?_
        have hpair : σ ≫ CubeCat.pair (𝟙 L) (dmToOne t) =
            CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t)) ≫ cubeLift σ := by
          apply CubeCat.prod_hom_ext
          · change (σ ≫ CubeCat.pair (𝟙 L) (dmToOne t)) ≫ CubeCat.wk L =
              (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t)) ≫ cubeLift σ) ≫ CubeCat.wk L
            rw [Category.assoc, Category.assoc, cubeLift_wk, ← Category.assoc]
            dsimp only [CubeCat.wk]
            rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, CubeCat.pair_snd, Category.assoc]
            have hs : cubeLift σ ≫ CubeCat.snd L CubeCat.one = CubeCat.snd M CubeCat.one := CubeCat.pair_snd ..
            rw [hs, CubeCat.pair_snd]; rfl
        refine (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ g) (m g a).1).trans ?_
        refine (heq_of_eq (Y.fam.restr_comp (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t))) (cubeLift σ) (CubeCat.wk L ≫ g) (m g a).1)).trans ?_
        rw [hm σ g a]
        have hcast2 : ∀ (f₁ f₂ : CubeCat.prod M CubeCat.one ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t))) f₂ (cast (congrArg Y.fam.fiber hf) y))
              (Y.fam.restr (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t))) f₁ y) := by
          rintro _ _ rfl _; rfl
        exact (hcast2 _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc] :
            cubeLift σ ≫ CubeCat.wk L ≫ g = CubeCat.wk M ≫ σ ≫ g).symm _).trans (cast_heq _ _).symm
  fibReplRecOverZero (SuspPre A) Y η hη f x

/-- Strict β-rule on `north`. -/
theorem cubicalSuspRec_north {A : HSFam.{0} CubeCat.zero} {K : CubeCat} (Y : FibFam.{u} K)
    (n s : Y.fam.fiber (𝟙 K)) (m hm) :
    cubicalSuspRec (A := A) Y n s m hm (𝟙 K) cubicalSuspNorth = n := by
  dsimp only [cubicalSuspRec, cubicalSuspNorth]
  rw [fibReplRecOverZero_eta]
  apply eq_of_heq
  exact (cast_heq _ _).trans (heq_of_eq (Y.fam.restr_id (𝟙 K) n))

/-- Strict β-rule on `south`. -/
theorem cubicalSuspRec_south {A : HSFam.{0} CubeCat.zero} {K : CubeCat} (Y : FibFam.{u} K)
    (n s : Y.fam.fiber (𝟙 K)) (m hm) :
    cubicalSuspRec (A := A) Y n s m hm (𝟙 K) cubicalSuspSouth = s := by
  dsimp only [cubicalSuspRec, cubicalSuspSouth]
  rw [fibReplRecOverZero_eta]
  apply eq_of_heq
  exact (cast_heq _ _).trans (heq_of_eq (Y.fam.restr_id (𝟙 K) s))

/-- Strict β-rule on `merid a r`. -/
theorem cubicalSuspRec_merid {A : HSFam.{0} CubeCat.zero} {K : CubeCat} (Y : FibFam.{u} K)
    (n s : Y.fam.fiber (𝟙 K)) (m hm)
    {J : CubeCat} (f : J ⟶ K) (a : A.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    HEq (cubicalSuspRec (A := A) Y n s m hm f (cubicalSuspMerid a t))
      (Y.fam.restr (CubeCat.pair (𝟙 J) (dmToOne t)) (CubeCat.wk J ≫ f) (m f a).1) := by
  dsimp only [cubicalSuspRec, cubicalSuspMerid]
  rw [fibReplRecOverZero_eta]
  exact cast_heq _ _

/-! ## 4. The Kan-Fibrant Cubical 2-Sphere `cubicalS2 := cubicalSusp cubicalS1.fam` -/

/-- The Kan-fibrant cubical 2-sphere $S^2 := \Sigma S^1$ at universe level `0`!
    A genuine 2-dimensional higher inductive type invisible to 1-truncated models. -/
def cubicalS2 : FibFam.{0} CubeCat.zero := cubicalSusp cubicalS1.fam

/-- North pole of $S^2$. -/
def cubicalS2North {J : CubeCat} {f : J ⟶ CubeCat.zero} : cubicalS2.fam.fiber f :=
  cubicalSuspNorth (A := cubicalS1.fam) (f := f)

/-- South pole of $S^2$. -/
def cubicalS2South {J : CubeCat} {f : J ⟶ CubeCat.zero} : cubicalS2.fam.fiber f :=
  cubicalSuspSouth (A := cubicalS1.fam) (f := f)

/-- Meridian of $S^2$ indexed by a point `x : cubicalS1` and interval coordinate `r`. -/
def cubicalS2Merid {J : CubeCat} {f : J ⟶ CubeCat.zero}
    (x : cubicalS1.fam.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) :
    cubicalS2.fam.fiber f :=
  cubicalSuspMerid (A := cubicalS1.fam) (f := f) x r

/-- The generating 2-surface of $S^2$: `surf (r₁, r₂) := merid (loop r₁) r₂`!
    Its 4 boundary edges are:
    - `r₂ = ⊥` ↦ `north`
    - `r₂ = ⊤` ↦ `south`
    - `r₁ = ⊥` ↦ `merid base r₂`
    - `r₁ = ⊤` ↦ `merid base r₂` -/
def cubicalS2Surface {J : CubeCat} {f : J ⟶ CubeCat.zero} (r₁ r₂ : FreeDM J.dim) :
    cubicalS2.fam.fiber f :=
  cubicalS2Merid (f := f) (cubicalS1Loop r₁) r₂

theorem cubicalS2Surface_bot_r {J : CubeCat} {f : J ⟶ CubeCat.zero} (r₁ : FreeDM J.dim) :
    cubicalS2Surface (f := f) r₁ FreeDM.bot = cubicalS2North (f := f) :=
  cubicalSuspMerid_bot (A := cubicalS1.fam) (cubicalS1Loop r₁)

theorem cubicalS2Surface_top_r {J : CubeCat} {f : J ⟶ CubeCat.zero} (r₁ : FreeDM J.dim) :
    cubicalS2Surface (f := f) r₁ FreeDM.top = cubicalS2South (f := f) :=
  cubicalSuspMerid_top (A := cubicalS1.fam) (cubicalS1Loop r₁)

theorem cubicalS2Surface_bot_l {J : CubeCat} {f : J ⟶ CubeCat.zero} (r₂ : FreeDM J.dim) :
    cubicalS2Surface (f := f) FreeDM.bot r₂ = cubicalS2Merid (f := f) cubicalS1Base r₂ := by
  dsimp only [cubicalS2Surface]
  rw [cubicalS1Loop_bot]

theorem cubicalS2Surface_top_l {J : CubeCat} {f : J ⟶ CubeCat.zero} (r₂ : FreeDM J.dim) :
    cubicalS2Surface (f := f) FreeDM.top r₂ = cubicalS2Merid (f := f) cubicalS1Base r₂ := by
  dsimp only [cubicalS2Surface]
  rw [cubicalS1Loop_top]

end Cubical

end

end
