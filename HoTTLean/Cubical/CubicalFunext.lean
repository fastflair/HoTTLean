module

public import HoTTLean.Cubical.UHomSeqId
public import HoTTLean.Model.Unstructured.Interpretation

/-!
# Swan-Id ↔ Path Deformation Retraction & Cubical Function Extensionality in `cubicalUHomSeq`

Provides the first half of M4.6 (cubical function extensionality in `Cubical.cubicalUHomSeq`):
1. **Swan-Id ↔ Path deformation retraction**:
   - `swanToPath` and `pathToSwan` (with cofibration `Face.bot`, strictly natural under cube pullbacks),
   - `swanToPath_pathToSwan : swanToPath (pathToSwan p) = p`,
   - `swanId_retractPath`: explicit cubical path over `I × 1` from any `sw : SwanIdElem A a₀ a₁ (𝟙 I)`
     to `pathToSwan (swanToPath sw)` using cofibration `φ|_{wk I} ∧ (j = 0)`.
2. **Fiberwise & semantic cubical `funext`**:
   - `funextPath` / `funextSwan`: swaps the interval dimension with the domain argument `a : A`
     to turn a pointwise Swan-Id homotopy `∀ a, SwanId (B a) (f a) (g a)` into a Swan-Id proof
     `SwanId (Π A B) f g`.
   - `cubicalFunextTerm`: semantic term `Γ ⟶ cubicalUHomSeq[0].Tm` over any context `Γ`.
   - `cubicalFunextWitness : ChosenTerminal.terminal ⟶ cubicalUHomSeq[1].Tm` inhabiting the closed
     semantic type `cubicalFunextTy` of
     `∀ (A : Type) (B : A → Type) (f g : (a : A) → B a), (∀ a, Identity (f a) (g a)) → Identity f g`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! ## 1. Swan-Id ↔ Path Deformation Retraction -/

section SwanPathBridge

universe u

/-- Forget the cofibration of a `SwanIdElem` to obtain its underlying cubical `Path`. -/
def swanToPath {I J : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)} {g : J ⟶ I}
    (sw : SwanIdElem A a₀ a₁ g) : (pshPathFam A a₀ a₁).fiber g :=
  sw.1.1

/-- Embed any cubical `Path` into `SwanIdElem` with trivial cofibration `Face.bot`. -/
def pathToSwan {I J : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)} {g : J ⟶ I}
    (p : (pshPathFam A a₀ a₁).fiber g) : SwanIdElem A a₀ a₁ g :=
  ⟨(p, Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

theorem swanToPath_pathToSwan {I J : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)} {g : J ⟶ I}
    (p : (pshPathFam A a₀ a₁).fiber g) :
    swanToPath (pathToSwan p) = p := rfl

theorem pathToSwan_restr {I J K : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)}
    (f : K ⟶ J) (g : J ⟶ I) (p : (pshPathFam A a₀ a₁).fiber g) :
    (pshSwanIdFam A a₀ a₁).restr f g (pathToSwan p) =
      pathToSwan ((pshPathFam A a₀ a₁).restr f g p) := by
  apply SwanIdElem.ext
  · rfl
  · ext ρ; rfl

/-- Pulling a cubical path along `r : J ⟶ I` preserves its underlying element up to `HEq`. -/
theorem pshPathFam_restr_val_heq {I J : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)}
    (r : J ⟶ I) {B : HSFam.{u} J} (hB : A.pull r = B)
    {b₀ b₁ : B.fiber (𝟙 J)} (hb₀ : HEq (A.restr r (𝟙 I) a₀) b₀) (hb₁ : HEq (A.restr r (𝟙 I) a₁) b₁)
    (p : (pshPathFam A a₀ a₁).fiber (𝟙 I))
    (q : (pshPathFam B b₀ b₁).fiber (𝟙 J))
    (h : HEq ((pshPathFam A a₀ a₁).restr r (𝟙 I) p) q) :
    HEq (A.restr (cubeLift r) (CubeCat.wk I ≫ 𝟙 I) p.1) q.1 := by
  subst hB; cases eq_of_heq hb₀; cases eq_of_heq hb₁
  have hsub : ∀ {α₁ α₂ : Type u} (_ : α₁ = α₂) {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
      (_ : HEq P₁ P₂) (u₁ : Subtype P₁) (u₂ : Subtype P₂), HEq u₁ u₂ → HEq u₁.1 u₂.1 := by
    rintro _ _ rfl _ _ hP' _ _ hu; cases eq_of_heq hP'; cases eq_of_heq hu; rfl
  have hm : CubeCat.wk J ≫ r ≫ 𝟙 I = (CubeCat.wk J ≫ 𝟙 J) ≫ r := by simp
  have hfib : A.fiber (CubeCat.wk J ≫ r ≫ 𝟙 I) = (A.pull r).fiber (CubeCat.wk J ≫ 𝟙 J) :=
    congrArg A.fiber hm
  have hP : HEq
      (fun x : A.fiber (CubeCat.wk J ≫ r ≫ 𝟙 I) =>
        HEq (A.restr (CubeCat.face0 J) (CubeCat.wk J ≫ r ≫ 𝟙 I) x) (A.restr (r ≫ 𝟙 I) (𝟙 I) a₀) ∧
        HEq (A.restr (CubeCat.face1 J) (CubeCat.wk J ≫ r ≫ 𝟙 I) x) (A.restr (r ≫ 𝟙 I) (𝟙 I) a₁))
      (fun x : (A.pull r).fiber (CubeCat.wk J ≫ 𝟙 J) =>
        HEq ((A.pull r).restr (CubeCat.face0 J) (CubeCat.wk J ≫ 𝟙 J) x) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₀)) ∧
        HEq ((A.pull r).restr (CubeCat.face1 J) (CubeCat.wk J ≫ 𝟙 J) x) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₁))) := by
    have h0 : HEq (A.restr (r ≫ 𝟙 I) (𝟙 I) a₀) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₀)) :=
      (A.restr_heq_of_eq (Category.comp_id r) (𝟙 I) a₀).trans
        (heq_of_eq ((A.pull r).restr_id (𝟙 J) (A.restr r (𝟙 I) a₀))).symm
    have h1 : HEq (A.restr (r ≫ 𝟙 I) (𝟙 I) a₁) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₁)) :=
      (A.restr_heq_of_eq (Category.comp_id r) (𝟙 I) a₁).trans
        (heq_of_eq ((A.pull r).restr_id (𝟙 J) (A.restr r (𝟙 I) a₁))).symm
    have hgen : ∀ (g₁ g₂ : CubeCat.prod J CubeCat.one ⟶ I) (_ : g₁ = g₂),
        HEq (fun x : A.fiber g₁ =>
            HEq (A.restr (CubeCat.face0 J) g₁ x) (A.restr (r ≫ 𝟙 I) (𝟙 I) a₀) ∧
            HEq (A.restr (CubeCat.face1 J) g₁ x) (A.restr (r ≫ 𝟙 I) (𝟙 I) a₁))
          (fun x : A.fiber g₂ =>
            HEq (A.restr (CubeCat.face0 J) g₂ x) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₀)) ∧
            HEq (A.restr (CubeCat.face1 J) g₂ x) ((A.pull r).restr (𝟙 J) (𝟙 J) (A.restr r (𝟙 I) a₁))) := by
      rintro g _ rfl
      exact heq_of_eq (funext fun x => propext ⟨fun ⟨hx0, hx1⟩ => ⟨hx0.trans h0, hx1.trans h1⟩,
        fun ⟨hx0, hx1⟩ => ⟨hx0.trans h0.symm, hx1.trans h1.symm⟩⟩)
    exact hgen _ _ hm
  exact (cast_heq _ _).symm.trans (hsub hfib hP ((pshPathFam A a₀ a₁).restr r (𝟙 I) p) q h)

/-- Explicit cubical path over `I × 1` from `sw = (p, φ)` (at `j = 0`) to
    `pathToSwan (swanToPath sw) = (p, ⊥)` (at `j = 1`), using cofibration `φ|_{wk I} ∧ (j = 0)`. -/
def swanId_retractPath {I : CubeCat} {A : HSFam.{u} I} {a₀ a₁ : A.fiber (𝟙 I)}
    (sw : SwanIdElem A a₀ a₁ (𝟙 I)) :
    (pshPathFam (pshSwanIdFam A a₀ a₁) sw (pathToSwan (swanToPath sw))).fiber (𝟙 I) :=
  let p_wk : (pshPathFam A a₀ a₁).fiber (CubeCat.wk I ≫ 𝟙 I) :=
    (pshPathFam A a₀ a₁).restr (CubeCat.wk I) (𝟙 I) sw.1.1
  let cof_wk : Face (CubeCat.prod I CubeCat.one).dim :=
    Face.and (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))
  let elem : SwanIdElem A a₀ a₁ (CubeCat.wk I ≫ 𝟙 I) :=
    ⟨(p_wk, cof_wk), fun {K} σ hσ => by
      have hφ : sw.1.2.holds (σ ≫ CubeCat.wk I) := by
        have h1 := (Face.holds_and_iff _ _ σ).mp hσ |>.1
        exact (Face.holds_subst_iff sw.1.2 (CubeCat.wk I) σ).mp h1
      dsimp only [p_wk, pshPathFam]
      have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
          (hg' : cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I = g'),
          HEq (A.restr (cubeLift σ) g' (cast (congrArg A.fiber hg')
              (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)))
            (A.restr (cubeLift σ) (cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I)
              (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)) := by
        rintro _ rfl; rfl
      refine (hcast _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc])).trans ?_
      refine (heq_of_eq (A.restr_comp (cubeLift σ) (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1).symm).trans ?_
      have hcl : cubeLift σ ≫ cubeLift (CubeCat.wk I) = cubeLift (σ ≫ CubeCat.wk I) := by
        apply CubeCat.prod_hom_ext
        · change (cubeLift σ ≫ cubeLift (CubeCat.wk I)) ≫ CubeCat.wk I = cubeLift (σ ≫ CubeCat.wk I) ≫ CubeCat.wk I
          rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc, cubeLift_wk]
        · rw [Category.assoc]
          have h1 : cubeLift (CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one :=
            CubeCat.pair_snd ..
          have h2 : cubeLift σ ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one = CubeCat.snd K CubeCat.one :=
            CubeCat.pair_snd ..
          have h3 : cubeLift (σ ≫ CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd K CubeCat.one :=
            CubeCat.pair_snd ..
          rw [h1, h2, h3]
      refine (A.restr_heq_of_eq hcl (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1).trans ?_
      refine (sw.2 (σ ≫ CubeCat.wk I) hφ).trans ?_
      exact A.restr_heq_of_eq (by simp) (𝟙 I) a₀⟩
  ⟨elem, ⟨by
    have h0 : (pshSwanIdFam A a₀ a₁).restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) elem =
        cast (congrArg (SwanIdElem A a₀ a₁) (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]))
          ((pshSwanIdFam A a₀ a₁).restr (𝟙 I) (𝟙 I) sw) := by
      apply SwanIdElem.ext
      · dsimp only [elem, p_wk, pshSwanIdFam, pshPathFam]
        have hsub : ∀ {g₁ g₂ : I ⟶ I} (_ : g₁ = g₂) (x : SwanIdElem A a₀ a₁ g₁),
            HEq (cast (congrArg (SwanIdElem A a₀ a₁) ‹g₁ = g₂›) x).1.1.1 x.1.1.1 := by
          rintro _ _ rfl _; rfl
        refine eq_of_heq (by
          refine (cast_heq _ _).trans ?_
          have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
              (hg' : cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I = g'),
              HEq (A.restr (cubeLift (CubeCat.face0 I)) g' (cast (congrArg A.fiber hg')
                  (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)))
                (A.restr (cubeLift (CubeCat.face0 I)) (cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I)
                  (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)) := by
            rintro _ rfl; rfl
          refine (hcast _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc])).trans ?_
          refine (heq_of_eq (A.restr_comp (cubeLift (CubeCat.face0 I)) (cubeLift (CubeCat.wk I)) _ sw.1.1.1).symm).trans ?_
          have hcl : cubeLift (CubeCat.face0 I) ≫ cubeLift (CubeCat.wk I) = cubeLift (𝟙 I) := by
            apply CubeCat.prod_hom_ext
            · change (cubeLift (CubeCat.face0 I) ≫ cubeLift (CubeCat.wk I)) ≫ CubeCat.wk I = cubeLift (𝟙 I) ≫ CubeCat.wk I
              rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc,
                CubeCat.face0_wk, cubeLift_wk]
            · rw [Category.assoc]
              have h1 : cubeLift (CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one :=
                CubeCat.pair_snd ..
              have h2 : cubeLift (CubeCat.face0 I) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one = CubeCat.snd I CubeCat.one :=
                CubeCat.pair_snd ..
              have h3 : cubeLift (𝟙 I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd I CubeCat.one :=
                CubeCat.pair_snd ..
              rw [h1, h2, h3]
          refine (A.restr_heq_of_eq hcl _ sw.1.1.1).trans ?_
          exact (cast_heq _ _).symm.trans
            (hsub (g₁ := 𝟙 I ≫ 𝟙 I) (g₂ := CubeCat.face0 I ≫ CubeCat.wk I ≫ 𝟙 I)
              (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])
              ((pshSwanIdFam A a₀ a₁).restr (𝟙 I) (𝟙 I) sw)).symm)
      · dsimp only [elem, cof_wk, pshSwanIdFam]
        have hsub : ∀ {g₁ g₂ : I ⟶ I} (_ : g₁ = g₂) (x : SwanIdElem A a₀ a₁ g₁),
            (cast (congrArg (SwanIdElem A a₀ a₁) ‹g₁ = g₂›) x).1.2 = x.1.2 := by
          rintro _ _ rfl _; rfl
        rw [hsub (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])]
        change Face.subst (CubeCat.face0 I)
            (Face.and (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) =
            Face.subst (𝟙 I) sw.1.2
        rw [face_subst_id]
        have h_and : Face.subst (CubeCat.face0 I) (Face.and (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) =
            Face.and (Face.subst (CubeCat.face0 I) (Face.subst (CubeCat.wk I) sw.1.2))
              (Face.subst (CubeCat.face0 I) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) := rfl
        rw [h_and, face_subst_comp, CubeCat.face0_wk, face_subst_id, face_subst_eq0]
        have hf0 : FreeDM.subst (CubeCat.face0 I) ((CubeCat.snd I CubeCat.one) 0) = FreeDM.bot :=
          congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
        rw [hf0]
        ext ρ; simp [Face.and, Face.eq0, K3.eval, FreeDM.bot, DM4.bot]
    exact (heq_of_eq h0).trans (cast_heq _ _),
  by
    have h1 : (pshSwanIdFam A a₀ a₁).restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) elem =
        cast (congrArg (SwanIdElem A a₀ a₁) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]))
          ((pshSwanIdFam A a₀ a₁).restr (𝟙 I) (𝟙 I) (pathToSwan (swanToPath sw))) := by
      apply SwanIdElem.ext
      · dsimp only [elem, p_wk, pshSwanIdFam, pshPathFam, pathToSwan, swanToPath]
        have hsub : ∀ {g₁ g₂ : I ⟶ I} (_ : g₁ = g₂) (x : SwanIdElem A a₀ a₁ g₁),
            HEq (cast (congrArg (SwanIdElem A a₀ a₁) ‹g₁ = g₂›) x).1.1.1 x.1.1.1 := by
          rintro _ _ rfl _; rfl
        refine eq_of_heq (by
          refine (cast_heq _ _).trans ?_
          have hcast : ∀ (g' : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
              (hg' : cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I = g'),
              HEq (A.restr (cubeLift (CubeCat.face1 I)) g' (cast (congrArg A.fiber hg')
                  (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)))
                (A.restr (cubeLift (CubeCat.face1 I)) (cubeLift (CubeCat.wk I) ≫ CubeCat.wk I ≫ 𝟙 I)
                  (A.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) sw.1.1.1)) := by
            rintro _ rfl; rfl
          refine (hcast _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc])).trans ?_
          refine (heq_of_eq (A.restr_comp (cubeLift (CubeCat.face1 I)) (cubeLift (CubeCat.wk I)) _ sw.1.1.1).symm).trans ?_
          have hcl : cubeLift (CubeCat.face1 I) ≫ cubeLift (CubeCat.wk I) = cubeLift (𝟙 I) := by
            apply CubeCat.prod_hom_ext
            · change (cubeLift (CubeCat.face1 I) ≫ cubeLift (CubeCat.wk I)) ≫ CubeCat.wk I = cubeLift (𝟙 I) ≫ CubeCat.wk I
              rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc,
                CubeCat.face1_wk, cubeLift_wk]
            · rw [Category.assoc]
              have h1 : cubeLift (CubeCat.wk I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one :=
                CubeCat.pair_snd ..
              have h2 : cubeLift (CubeCat.face1 I) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one = CubeCat.snd I CubeCat.one :=
                CubeCat.pair_snd ..
              have h3 : cubeLift (𝟙 I) ≫ CubeCat.snd I CubeCat.one = CubeCat.snd I CubeCat.one :=
                CubeCat.pair_snd ..
              rw [h1, h2, h3]
          refine (A.restr_heq_of_eq hcl _ sw.1.1.1).trans ?_
          exact (cast_heq _ _).symm.trans
            (hsub (g₁ := 𝟙 I ≫ 𝟙 I) (g₂ := CubeCat.face1 I ≫ CubeCat.wk I ≫ 𝟙 I)
              (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp])
              ((pshSwanIdFam A a₀ a₁).restr (𝟙 I) (𝟙 I) (pathToSwan (swanToPath sw)))).symm)
      · dsimp only [elem, cof_wk, pshSwanIdFam, pathToSwan]
        have hsub : ∀ {g₁ g₂ : I ⟶ I} (_ : g₁ = g₂) (x : SwanIdElem A a₀ a₁ g₁),
            (cast (congrArg (SwanIdElem A a₀ a₁) ‹g₁ = g₂›) x).1.2 = x.1.2 := by
          rintro _ _ rfl _; rfl
        rw [hsub (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp])]
        change Face.subst (CubeCat.face1 I)
            (Face.and (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) =
            Face.subst (𝟙 I) Face.bot
        rw [face_subst_id]
        have h_and : Face.subst (CubeCat.face1 I) (Face.and (Face.subst (CubeCat.wk I) sw.1.2) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) =
            Face.and (Face.subst (CubeCat.face1 I) (Face.subst (CubeCat.wk I) sw.1.2))
              (Face.subst (CubeCat.face1 I) (Face.eq0 ((CubeCat.snd I CubeCat.one) 0))) := rfl
        rw [h_and, face_subst_eq0]
        have hf1 : FreeDM.subst (CubeCat.face1 I) ((CubeCat.snd I CubeCat.one) 0) = FreeDM.top :=
          congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
        rw [hf1]
        ext ρ; simp [Face.and, Face.eq0, Face.bot, Face.subst, K3.eval, FreeDM.top, DM4.top]
    exact (heq_of_eq h1).trans (cast_heq _ _)⟩⟩

end SwanPathBridge

/-! ## 2. Cubical Function Extensionality in `cubicalUHomSeq` -/

section CubicalFunext

universe u

/-- Evaluating a dependent `HSFam` at a point `(σ : K ⟶ I, a : A.fiber σ)` yields an `HSFam K`. -/
def DepHSFam.atPoint {K I : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (σ : K ⟶ I) (a : A.fiber σ) : HSFam.{u} K where
  fiber τ := B.fiber (τ ≫ σ) (A.restr τ σ a)
  restr r τ b :=
    cast (congrArg (B.fiber (r ≫ τ ≫ σ)) (A.restr_comp r τ σ a).symm)
      (B.restr r (τ ≫ σ) b)
  restr_id τ b := eq_of_heq ((cast_heq _ _).trans (B.restr_id (τ ≫ σ) (A.restr τ σ a) b))
  restr_comp h r τ b := eq_of_heq (by
    refine (cast_heq _ _).trans ((B.restr_comp h r (τ ≫ σ) (A.restr τ σ a) b).trans ?_)
    have haux : ∀ (x₁ x₂ : A.fiber (r ≫ τ ≫ σ)) (_ : x₁ = x₂) (y : B.fiber (r ≫ τ ≫ σ) x₁),
        HEq (B.restr h (r ≫ τ ≫ σ) y)
            (B.restr h (r ≫ τ ≫ σ) (cast (congrArg (B.fiber (r ≫ τ ≫ σ)) ‹x₁ = x₂›) y)) := by
      rintro _ _ rfl _; rfl
    exact (haux _ _ (A.restr_comp r τ σ a).symm (B.restr r (τ ≫ σ) b)).trans (cast_heq _ _).symm)

/-- Viewing `b : B.fiber σ a` as an element of `(B.atPoint σ a).fiber (𝟙 K)`. -/
def DepHSFam.atPointElem {K I : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (σ : K ⟶ I) (a : A.fiber σ) (b : B.fiber σ a) : (B.atPoint σ a).fiber (𝟙 K) :=
  cast (by
    dsimp only [DepHSFam.atPoint]
    have hfib : ∀ (g₁ g₂ : K ⟶ I) (_ : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
        HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hfib _ _ (Category.id_comp σ).symm _ _ (heq_of_eq (A.restr_id σ a)).symm) b

theorem DepHSFam.atPointElem_heq {K I : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (σ : K ⟶ I) (a : A.fiber σ) (b : B.fiber σ a) :
    HEq (B.atPointElem σ a b) b :=
  cast_heq _ _

theorem DepHSFam.atPoint_pull {L K I : CubeCat} {A : HSFam.{u} I} (B : DepHSFam.{u} A)
    (τ : L ⟶ K) (σ : K ⟶ I) (a : A.fiber σ) :
    (B.atPoint σ a).pull τ = B.atPoint (τ ≫ σ) (A.restr τ σ a) := by
  apply HSFam.ext (fun {M} ρ => by
    dsimp only [HSFam.pull, DepHSFam.atPoint]
    have hfib : ∀ (g₁ g₂ : M ⟶ I) (_ : g₁ = g₂) (x₁ : A.fiber g₁) (x₂ : A.fiber g₂),
        HEq x₁ x₂ → B.fiber g₁ x₁ = B.fiber g₂ x₂ := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hfib _ _ (Category.assoc ρ τ σ) _ _ (heq_of_eq (A.restr_comp ρ τ σ a)))
  · intro M N r ρ x₁ x₂ hx
    dsimp only [HSFam.pull, DepHSFam.atPoint]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have haux : ∀ (g₁ g₂ : N ⟶ I) (_ : g₁ = g₂) (a₁ : A.fiber g₁) (a₂ : A.fiber g₂)
        (_ : HEq a₁ a₂) (y₁ : B.fiber g₁ a₁) (y₂ : B.fiber g₂ a₂),
        HEq y₁ y₂ → HEq (B.restr r g₁ y₁) (B.restr r g₂ y₂) := by
      rintro _ _ rfl _ _ ha _ _ hy; cases eq_of_heq ha; cases eq_of_heq hy; rfl
    exact haux _ _ (Category.assoc ρ τ σ) _ _ (heq_of_eq (A.restr_comp ρ τ σ a)) _ _ hx

/-- Helper: given a cubical function `h` mapping each `(σ : K ⟶ I, a : A(σ))` to a
    `SwanIdElem` between `f(a)` and `g(a)` in `B.atPoint σ a`, swap the interval dimension to
    obtain a cubical path `funextPath : (pshPathFam (fibPiFam A B).fam f g).fiber (𝟙 I)`. -/
def funextPath {I : CubeCat} (A : FibFam.{u} I) (B : DepFibFam.{u} A)
    (f g : (fibPiFam A B).fam.fiber (𝟙 I))
    (h : ∀ {K : CubeCat} (σ : K ⟶ I) (a : A.fam.fiber σ),
      SwanIdElem (B.fam.atPoint σ a)
        (B.fam.atPointElem σ a (f.1 σ a)) (B.fam.atPointElem σ a (g.1 σ a)) (𝟙 K))
    (hnat : ∀ {L K : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) (a : A.fam.fiber σ),
      HEq (B.fam.restr (cubeLift τ) ((CubeCat.wk K ≫ 𝟙 K) ≫ σ) (h σ a).1.1.1)
          (h (τ ≫ σ) (A.fam.restr τ σ a)).1.1.1) :
    (pshPathFam (fibPiFam A B).fam f g).fiber (𝟙 I) :=
  let p_val : ∀ {K : CubeCat} (τ : K ⟶ CubeCat.prod I CubeCat.one)
      (a : A.fam.fiber (τ ≫ CubeCat.wk I ≫ 𝟙 I)),
      B.fam.fiber (τ ≫ CubeCat.wk I ≫ 𝟙 I) a := fun {K} τ a =>
    let sec : K ⟶ CubeCat.prod K CubeCat.one := CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd I CubeCat.one)
    let σ : K ⟶ I := τ ≫ CubeCat.wk I ≫ 𝟙 I
    have hsec_wk : sec ≫ (CubeCat.wk K ≫ 𝟙 K) ≫ σ = σ := by
      have hpf : sec ≫ CubeCat.wk K = 𝟙 K := CubeCat.pair_fst ..
      rw [Category.comp_id, ← Category.assoc, hpf, Category.id_comp]
    have ha_eq : HEq (A.fam.restr sec ((CubeCat.wk K ≫ 𝟙 K) ≫ σ) (A.fam.restr (CubeCat.wk K ≫ 𝟙 K) σ a)) a := by
      refine (heq_of_eq (A.fam.restr_comp sec (CubeCat.wk K ≫ 𝟙 K) σ a).symm).trans ?_
      have hpf : sec ≫ CubeCat.wk K ≫ 𝟙 K = 𝟙 K := by
        rw [Category.comp_id]; exact CubeCat.pair_fst ..
      exact (A.fam.restr_heq_of_eq hpf σ a).trans (heq_of_eq (A.fam.restr_id σ a))
    cast (by
      have hfib : ∀ (g₁ g₂ : K ⟶ I) (_ : g₁ = g₂) (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂),
          HEq a₁ a₂ → B.fam.fiber g₁ a₁ = B.fam.fiber g₂ a₂ := by
        rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
      exact hfib _ _ hsec_wk _ _ ha_eq)
      (B.fam.restr sec ((CubeCat.wk K ≫ 𝟙 K) ≫ σ) (h σ a).1.1.1)
  let p : (fibPiFam A B).fam.fiber (CubeCat.wk I ≫ 𝟙 I) :=
    ⟨p_val, fun {L K} r τ a => by
      dsimp only [p_val]
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hcast : ∀ (g₁ g₂ : K ⟶ I) (_ : g₁ = g₂) (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂)
          (_ : HEq a₁ a₂) (z₁ : B.fam.fiber g₁ a₁) (z₂ : B.fam.fiber g₂ a₂),
          HEq z₁ z₂ → HEq (B.fam.restr r g₂ z₂) (B.fam.restr r g₁ z₁) := by
        rintro _ _ rfl _ _ ha _ _ hz; cases eq_of_heq ha; cases eq_of_heq hz; rfl
      let secK : K ⟶ CubeCat.prod K CubeCat.one := CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd I CubeCat.one)
      let σK : K ⟶ I := τ ≫ CubeCat.wk I ≫ 𝟙 I
      have hsec_wkK : secK ≫ (CubeCat.wk K ≫ 𝟙 K) ≫ σK = σK := by
        have hpf : secK ≫ CubeCat.wk K = 𝟙 K := CubeCat.pair_fst ..
        rw [Category.comp_id, ← Category.assoc, hpf, Category.id_comp]
      have ha_eqK : HEq (A.fam.restr secK ((CubeCat.wk K ≫ 𝟙 K) ≫ σK) (A.fam.restr (CubeCat.wk K ≫ 𝟙 K) σK a)) a := by
        refine (heq_of_eq (A.fam.restr_comp secK (CubeCat.wk K ≫ 𝟙 K) σK a).symm).trans ?_
        have hpf : secK ≫ CubeCat.wk K ≫ 𝟙 K = 𝟙 K := by
          rw [Category.comp_id]; exact CubeCat.pair_fst ..
        exact (A.fam.restr_heq_of_eq hpf σK a).trans (heq_of_eq (A.fam.restr_id σK a))
      refine (hcast _ _ hsec_wkK _ _ ha_eqK _ _ (cast_heq _ _).symm).trans ?_
      refine (B.fam.restr_comp r secK ((CubeCat.wk K ≫ 𝟙 K) ≫ σK) _ (h σK a).1.1.1).symm.trans ?_
      let secL : L ⟶ CubeCat.prod L CubeCat.one := CubeCat.pair (𝟙 L) ((r ≫ τ) ≫ CubeCat.snd I CubeCat.one)
      have hsec_nat : r ≫ secK = secL ≫ cubeLift r := by
        apply CubeCat.prod_hom_ext
        · change (r ≫ secK) ≫ CubeCat.wk K = (secL ≫ cubeLift r) ≫ CubeCat.wk K
          have hpfK : secK ≫ CubeCat.wk K = 𝟙 K := CubeCat.pair_fst ..
          have hpfL : secL ≫ CubeCat.wk L = 𝟙 L := CubeCat.pair_fst ..
          rw [Category.assoc, hpfK, Category.comp_id, Category.assoc, cubeLift_wk,
            ← Category.assoc, hpfL, Category.id_comp]
        · rw [Category.assoc, Category.assoc]
          have hsndL : cubeLift r ≫ CubeCat.snd K CubeCat.one = CubeCat.snd L CubeCat.one := CubeCat.pair_snd ..
          rw [hsndL, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc]
      refine (B.fam.restr_heq_of_eq hsec_nat _ _).trans ?_
      refine (B.fam.restr_comp secL (cubeLift r) ((CubeCat.wk K ≫ 𝟙 K) ≫ σK) _ (h σK a).1.1.1).trans ?_
      have hhn := hnat r (τ ≫ CubeCat.wk I ≫ 𝟙 I) a
      have haux : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I) (_ : g₁ = g₂)
          (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂) (_ : HEq a₁ a₂)
          (z₁ : B.fam.fiber g₁ a₁) (z₂ : B.fam.fiber g₂ a₂),
          HEq z₁ z₂ → HEq (B.fam.restr secL g₁ z₁) (B.fam.restr secL g₂ z₂) := by
        rintro _ _ rfl _ _ ha _ _ hz; cases eq_of_heq ha; cases eq_of_heq hz; rfl
      have hσ_eq : r ≫ (τ ≫ CubeCat.wk I ≫ 𝟙 I) = (r ≫ τ) ≫ CubeCat.wk I ≫ 𝟙 I := (Category.assoc ..).symm
      have hh_eq : ∀ (σ₁ σ₂ : L ⟶ I) (_ : σ₁ = σ₂) (a₁ : A.fam.fiber σ₁) (a₂ : A.fam.fiber σ₂),
          HEq a₁ a₂ → HEq (h σ₁ a₁).1.1.1 (h σ₂ a₂).1.1.1 := by
        rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
      have hstep := hhn.trans (hh_eq _ _ hσ_eq _ _ (A.fam.restr_heq_of_eq rfl _ a))
      exact haux _ _ (by simp only [Category.comp_id, Category.assoc, ← Category.assoc (cubeLift r), cubeLift_wk]) _ _
        ((heq_of_eq (A.fam.restr_comp (cubeLift r) (CubeCat.wk K ≫ 𝟙 K) _ a).symm).trans
          ((A.fam.restr_heq_of_eq (by simp only [Category.comp_id, cubeLift_wk]) _ a).trans
            (heq_of_eq (A.fam.restr_comp (CubeCat.wk L ≫ 𝟙 L) r _ a))))
        _ _ hstep⟩
  ⟨p, ⟨by
    have h0 : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂)
        (u₁ : (fibPiFam A B).fam.fiber g₁) (u₂ : (fibPiFam A B).fam.fiber g₂),
        (∀ {K : CubeCat} (σ : K ⟶ I) (a₁ : A.fam.fiber (σ ≫ g₁)) (a₂ : A.fam.fiber (σ ≫ g₂)),
          HEq a₁ a₂ → HEq (u₁.1 σ a₁) (u₂.1 σ a₂)) → HEq u₁ u₂ := by
      rintro _ _ rfl u₁ u₂ hu
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => eq_of_heq (hu σ a a HEq.rfl)))
    refine h0 _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ _ fun {K} σ a₁ a₂ ha => ?_
    dsimp only [fibPiFam, pshPiFam, p, p_val]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    have hsec0 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 I) ≫ CubeCat.snd I CubeCat.one) = CubeCat.face0 K := by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
      · have hf0 : CubeCat.face0 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i0 := CubeCat.pair_snd ..
        rw [CubeCat.pair_snd, Category.assoc, hf0]
        dsimp only [CubeCat.face0]; rw [CubeCat.pair_snd]; funext _; rfl
    refine (B.fam.restr_heq_of_eq hsec0 _ _).trans ?_
    let a₁' : A.fam.fiber ((σ ≫ CubeCat.face0 I) ≫ CubeCat.wk I ≫ 𝟙 I) :=
      cast (congrArg A.fam.fiber (Category.assoc σ (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I)).symm) a₁
    have hp0 := (h ((σ ≫ CubeCat.face0 I) ≫ CubeCat.wk I ≫ 𝟙 I) a₁').1.1.2.1
    dsimp only [DepHSFam.atPoint] at hp0
    refine ((cast_heq _ _).symm.trans hp0).trans ((cast_heq _ _).trans ?_)
    have hσ_eq : (σ ≫ CubeCat.face0 I) ≫ CubeCat.wk I ≫ 𝟙 I = σ ≫ 𝟙 I := by
      rw [Category.assoc, ← Category.assoc (CubeCat.face0 I), CubeCat.face0_wk, Category.id_comp]
    have hfg : ∀ (σ₁ σ₂ : K ⟶ I) (_ : σ₁ = σ₂) (x₁ : A.fam.fiber σ₁) (x₂ : A.fam.fiber σ₂),
        HEq x₁ x₂ → HEq (B.fam.restr (𝟙 K) (𝟙 K ≫ σ₁) (B.fam.atPointElem σ₁ x₁ (f.1 σ₁ x₁))) (f.1 σ₂ x₂) := by
      rintro σ₁ _ rfl x₁ _ hx; cases eq_of_heq hx
      exact (B.fam.restr_id (𝟙 K ≫ σ₁) _ _).trans (B.fam.atPointElem_heq σ₁ x₁ (f.1 σ₁ x₁))
    exact (hfg _ _ hσ_eq _ _ ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))).trans (cast_heq _ _).symm,
  by
    have h1 : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂)
        (u₁ : (fibPiFam A B).fam.fiber g₁) (u₂ : (fibPiFam A B).fam.fiber g₂),
        (∀ {K : CubeCat} (σ : K ⟶ I) (a₁ : A.fam.fiber (σ ≫ g₁)) (a₂ : A.fam.fiber (σ ≫ g₂)),
          HEq a₁ a₂ → HEq (u₁.1 σ a₁) (u₂.1 σ a₂)) → HEq u₁ u₂ := by
      rintro _ _ rfl u₁ u₂ hu
      exact heq_of_eq (Subtype.ext (funext fun K => funext fun σ => funext fun a => eq_of_heq (hu σ a a HEq.rfl)))
    refine h1 _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _ _ fun {K} σ a₁ a₂ ha => ?_
    dsimp only [fibPiFam, pshPiFam, p, p_val]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    have hsec1 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face1 I) ≫ CubeCat.snd I CubeCat.one) = CubeCat.face1 K := by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
      · have hf1 : CubeCat.face1 I ≫ CubeCat.snd I CubeCat.one = CubeCat.toZero I ≫ CubeCat.i1 := CubeCat.pair_snd ..
        rw [CubeCat.pair_snd, Category.assoc, hf1]
        dsimp only [CubeCat.face1]; rw [CubeCat.pair_snd]; funext _; rfl
    refine (B.fam.restr_heq_of_eq hsec1 _ _).trans ?_
    let a₁' : A.fam.fiber ((σ ≫ CubeCat.face1 I) ≫ CubeCat.wk I ≫ 𝟙 I) :=
      cast (congrArg A.fam.fiber (Category.assoc σ (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I)).symm) a₁
    have hp1 := (h ((σ ≫ CubeCat.face1 I) ≫ CubeCat.wk I ≫ 𝟙 I) a₁').1.1.2.2
    dsimp only [DepHSFam.atPoint] at hp1
    refine ((cast_heq _ _).symm.trans hp1).trans ((cast_heq _ _).trans ?_)
    have hσ_eq : (σ ≫ CubeCat.face1 I) ≫ CubeCat.wk I ≫ 𝟙 I = σ ≫ 𝟙 I := by
      rw [Category.assoc, ← Category.assoc (CubeCat.face1 I), CubeCat.face1_wk, Category.id_comp]
    have hfg : ∀ (σ₁ σ₂ : K ⟶ I) (_ : σ₁ = σ₂) (x₁ : A.fam.fiber σ₁) (x₂ : A.fam.fiber σ₂),
        HEq x₁ x₂ → HEq (B.fam.restr (𝟙 K) (𝟙 K ≫ σ₁) (B.fam.atPointElem σ₁ x₁ (g.1 σ₁ x₁))) (g.1 σ₂ x₂) := by
      rintro σ₁ _ rfl x₁ _ hx; cases eq_of_heq hx
      exact (B.fam.restr_id (𝟙 K ≫ σ₁) _ _).trans (B.fam.atPointElem_heq σ₁ x₁ (g.1 σ₁ x₁))
    exact (hfg _ _ hσ_eq _ _ ((cast_heq _ _).trans (ha.trans (cast_heq _ _).symm))).trans (cast_heq _ _).symm⟩⟩

/-- Fiberwise cubical function extensionality into Swan's strict identity type:
    `funextSwan A B f g h hnat : SwanIdElem (fibPiFam A B).fam f g (𝟙 I)`. -/
def funextSwan {I : CubeCat} (A : FibFam.{u} I) (B : DepFibFam.{u} A)
    (f g : (fibPiFam A B).fam.fiber (𝟙 I))
    (h : ∀ {K : CubeCat} (σ : K ⟶ I) (a : A.fam.fiber σ),
      SwanIdElem (B.fam.atPoint σ a)
        (B.fam.atPointElem σ a (f.1 σ a)) (B.fam.atPointElem σ a (g.1 σ a)) (𝟙 K))
    (hnat : ∀ {L K : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I) (a : A.fam.fiber σ),
      HEq (B.fam.restr (cubeLift τ) ((CubeCat.wk K ≫ 𝟙 K) ≫ σ) (h σ a).1.1.1)
          (h (τ ≫ σ) (A.fam.restr τ σ a)).1.1.1) :
    SwanIdElem (fibPiFam A B).fam f g (𝟙 I) :=
  pathToSwan (funextPath A B f g h hnat)

/-! ### Semantic `cubicalFunext` in `cubicalUHomSeq[0]` -/

theorem fibUAtUnLam_tp {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B) :
    fibUAtUnLam B f hf ≫ fibUAt.{0, 4}.tp = B := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

/-- The pointwise equality type `∀ (a : A), Id (B a) (f a) (g a)` in `fibUAt.{0, 4}`. -/
def ptwiseIdTy {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f g : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (hg : g ≫ fibUAt.{0, 4}.tp = fibUAtPi B) :
    Γ ⟶ fibUAt.{0, 4}.Ty :=
  fibUAtPi (fibUAtId (fibUAtUnLam B f hf) (fibUAtUnLam B g hg)
    (fibUAtUnLam_tp B f hf) (fibUAtUnLam_tp B g hg))

theorem depFibAt_fam_eq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty) {I : CubeCatᵒᵖ} (γ : Γ.obj I)
    {K : CubeCat} (σ : K ⟶ I.unop) (a : (A.app I γ).down.fam.fiber σ) :
    (B.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.fam =
      (fibUAtDepFibFam B I.unop γ).fam.atPoint σ a := by
  apply HSFam.ext (fun τ => by
    dsimp only [fibUAtDepFibFam, fibUAtDepHSFam, DepHSFam.atPoint]
    exact congrArg (fun X : FibFam.{0} _ => X.fam.fiber (𝟙 _)) (fibUAtDepFibAt_pull B γ τ σ a))
  · intro M L r τ x₁ x₂ hx
    dsimp only [fibUAtDepFibFam, fibUAtDepHSFam, DepHSFam.atPoint]
    refine (?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    have haux : ∀ (X : FibFam.{0} L) (_ : (B.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.pull τ = X)
        (y₁ : (B.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.fam.fiber τ) (y₂ : X.fam.fiber (𝟙 L)),
        HEq y₁ y₂ → HEq ((B.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.fam.restr r τ y₁) (X.fam.restr r (𝟙 L) y₂) := by
      rintro _ rfl _ _ hy; cases eq_of_heq hy; rfl
    exact haux _ (fibUAtDepFibAt_pull B γ τ σ a) x₁ x₂ hx

/-- Extracted pointwise `SwanIdElem` from `h : Γ ⊢ ∀ (a : A), Id (B a) (f a) (g a)` at `(I, γ)`. -/
def cubicalFunextHFib {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f g : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (hg : g ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (h : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hh : h ≫ fibUAt.{0, 4}.tp = ptwiseIdTy B f g hf hg)
    {I : CubeCatᵒᵖ} (γ : Γ.obj I) {K : CubeCat}
    (σ : K ⟶ I.unop) (a : (A.app I γ).down.fam.fiber σ) :
    SwanIdElem ((fibUAtDepFibFam B I.unop γ).fam.atPoint σ a)
      ((fibUAtDepFibFam B I.unop γ).fam.atPointElem σ a
        ((cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
          (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)))
          (f.app I γ).down.2).1 σ a))
      ((fibUAtDepFibFam B I.unop γ).fam.atPointElem σ a
        ((cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
          (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
            congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)))
          (g.app I γ).down.2).1 σ a))
      (𝟙 K) :=
  let AI := (A.app I γ).down
  let BI := fibUAtDepFibFam B I.unop γ
  let fI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
    cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
      (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)))
      (f.app I γ).down.2
  let gI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
    cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
      (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)))
      (g.app I γ).down.2
  let h_unlam : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Tm :=
    fibUAtUnLam (fibUAtId (fibUAtUnLam B f hf) (fibUAtUnLam B g hg)
      (fibUAtUnLam_tp B f hf) (fibUAtUnLam_tp B g hg)) h hh
  let pt := fibUAtExtPt (A := A) γ σ a
  have hB_eq : (B.app (op K) pt).down.fam = BI.fam.atPoint σ a := depFibAt_fam_eq B γ σ a
  have htp_pt : (h_unlam.app (op K) pt).down.1.fam =
      pshSwanIdFam (BI.fam.atPoint σ a)
        (BI.fam.atPointElem σ a (fI.1 σ a)) (BI.fam.atPointElem σ a (gI.1 σ a)) := by
    have h1 : (h_unlam.app (op K) pt).down.1 =
        ((fibUAtId (fibUAtUnLam B f hf) (fibUAtUnLam B g hg)
          (fibUAtUnLam_tp B f hf) (fibUAtUnLam_tp B g hg)).app (op K) pt).down := rfl
    rw [h1]
    dsimp only [fibUAtId, fibSwanIdFam]
    have hf_val : HEq
        (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAtUnLam_tp B f hf) (op K)) pt)))
          ((fibUAtUnLam B f hf).app (op K) pt).down.2)
        (BI.fam.atPointElem σ a (fI.1 σ a)) := by
      refine (?_ : HEq _ (fI.1 σ a)).trans (BI.fam.atPointElem_heq σ a (fI.1 σ a)).symm
      dsimp only [fibUAtUnLam]
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      have hfn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality σ.op) γ)
      have hftpI : (f.app I γ).down.1 = fibPiFam AI BI :=
        show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)
      have hftpK : (f.app (op K) (Γ.map σ.op γ)).down.1 =
          fibPiFam (A.app (op K) (Γ.map σ.op γ)).down (fibUAtDepFibFam B K (Γ.map σ.op γ)) :=
        show ((f ≫ fibUAt.{0, 4}.tp).app (op K) (Γ.map σ.op γ)).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op K)) (Γ.map σ.op γ))
      have hsnd : ∀ {p q : Σ X : FibFam.{0} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      have hf2 : HEq (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K)) hftpK)
            (f.app (op K) (Γ.map σ.op γ)).down.2)
          ((fibPiFam AI BI).fam.restr σ (𝟙 I.unop) fI) := by
        refine (cast_heq _ _).trans ((hsnd hfn_nat).trans ?_)
        have haux : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
            HEq (X₁.fam.restr σ (𝟙 I.unop) z)
              (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
          rintro _ _ rfl _; rfl
        exact haux _ _ hftpI (f.app I γ).down.2
      have hval : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
          (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
          (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
          HEq fn₁ fn₂ →
          ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
          HEq (fn₁.1 (𝟙 K) x₁) (fn₂.1 (𝟙 K) x₂) := by
        rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
        cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
      have hAnat : (A.app (op K) (Γ.map σ.op γ)).down = AI.pull σ :=
        congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
      refine (hval _ _ hAnat _ _ (fibUAtDepFibFam_pull B σ γ) _ _ hf2 _ _ (cast_heq _ _)).trans ?_
      dsimp only [fibPiFam, pshPiFam]
      exact cast_heq _ _
    have hg_val : HEq
        (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAtUnLam_tp B g hg) (op K)) pt)))
          ((fibUAtUnLam B g hg).app (op K) pt).down.2)
        (BI.fam.atPointElem σ a (gI.1 σ a)) := by
      refine (?_ : HEq _ (gI.1 σ a)).trans (BI.fam.atPointElem_heq σ a (gI.1 σ a)).symm
      dsimp only [fibUAtUnLam]
      refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
      have hgn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (g.naturality σ.op) γ)
      have hgtpI : (g.app I γ).down.1 = fibPiFam AI BI :=
        show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)
      have hgtpK : (g.app (op K) (Γ.map σ.op γ)).down.1 =
          fibPiFam (A.app (op K) (Γ.map σ.op γ)).down (fibUAtDepFibFam B K (Γ.map σ.op γ)) :=
        show ((g ≫ fibUAt.{0, 4}.tp).app (op K) (Γ.map σ.op γ)).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op K)) (Γ.map σ.op γ))
      have hsnd : ∀ {p q : Σ X : FibFam.{0} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
        rintro _ _ rfl; rfl
      have hg2 : HEq (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K)) hgtpK)
            (g.app (op K) (Γ.map σ.op γ)).down.2)
          ((fibPiFam AI BI).fam.restr σ (𝟙 I.unop) gI) := by
        refine (cast_heq _ _).trans ((hsnd hgn_nat).trans ?_)
        have haux : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
            HEq (X₁.fam.restr σ (𝟙 I.unop) z)
              (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
          rintro _ _ rfl _; rfl
        exact haux _ _ hgtpI (g.app I γ).down.2
      have hval : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
          (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
          (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
          HEq fn₁ fn₂ →
          ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
          HEq (fn₁.1 (𝟙 K) x₁) (fn₂.1 (𝟙 K) x₂) := by
        rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
        cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
      have hAnat : (A.app (op K) (Γ.map σ.op γ)).down = AI.pull σ :=
        congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
      refine (hval _ _ hAnat _ _ (fibUAtDepFibFam_pull B σ γ) _ _ hg2 _ _ (cast_heq _ _)).trans ?_
      dsimp only [fibPiFam, pshPiFam]
      exact cast_heq _ _
    have hcong : ∀ (F₁ F₂ : HSFam.{0} K) (_ : F₁ = F₂)
        (u₁ v₁ : F₁.fiber (𝟙 K)) (u₂ v₂ : F₂.fiber (𝟙 K))
        (_ : HEq u₁ u₂) (_ : HEq v₁ v₂),
        pshSwanIdFam F₁ u₁ v₁ = pshSwanIdFam F₂ u₂ v₂ := by
      rintro _ _ rfl _ _ _ _ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
    exact hcong _ _ hB_eq _ _ _ _ hf_val hg_val
  cast (congrArg (fun F : HSFam.{0} K => F.fiber (𝟙 K)) htp_pt) (h_unlam.app (op K) pt).down.2

theorem cubicalFunextHNat {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f g : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (hg : g ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (h : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hh : h ≫ fibUAt.{0, 4}.tp = ptwiseIdTy B f g hf hg)
    {I : CubeCatᵒᵖ} (γ : Γ.obj I)
    {L K : CubeCat} (τ : L ⟶ K) (σ : K ⟶ I.unop) (a : (A.app I γ).down.fam.fiber σ) :
    HEq ((fibUAtDepFibFam B I.unop γ).fam.restr (cubeLift τ) ((CubeCat.wk K ≫ 𝟙 K) ≫ σ)
          (cubicalFunextHFib B f g hf hg h hh γ σ a).1.1.1)
        (cubicalFunextHFib B f g hf hg h hh γ (τ ≫ σ) ((A.app I γ).down.fam.restr τ σ a)).1.1.1 := by
  let AI := (A.app I γ).down
  let BI := fibUAtDepFibFam B I.unop γ
  let fI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
    cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
      (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)))
      (f.app I γ).down.2
  let gI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
    cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
      (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)))
      (g.app I γ).down.2
  let h_unlam : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Tm :=
    fibUAtUnLam (fibUAtId (fibUAtUnLam B f hf) (fibUAtUnLam B g hg)
      (fibUAtUnLam_tp B f hf) (fibUAtUnLam_tp B g hg)) h hh
  have hnat_u := congrArg ULift.down (ConcreteCategory.congr_hom (h_unlam.naturality τ.op) (fibUAtExtPt (A := A) γ σ a))
  have hsnd : ∀ {p q : Σ X : FibFam.{0} L, X.fam.fiber (𝟙 L)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have hres_u : HEq ((h_unlam.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.1.fam.restr τ (𝟙 K)
        (h_unlam.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.2)
      (h_unlam.app (op L) (fibUAtExtPt (A := A) γ (τ ≫ σ) (AI.fam.restr τ σ a))).down.2 := by
    refine (hsnd hnat_u).symm.trans ?_
    change (h_unlam.app (op L) (((fibUAt.{0, 4}.ext A).map τ.op) (fibUAtExtPt (A := A) γ σ a))).down.2 ≍ _
    rw [fibUAtExt_map_extPt]
  have haux_r : ∀ (F₁ F₂ : HSFam.{0} K) (_ : F₁ = F₂) (z₁ : F₁.fiber (𝟙 K)) (z₂ : F₂.fiber (𝟙 K)),
      HEq z₁ z₂ → HEq (F₂.restr τ (𝟙 K) z₂) (F₁.restr τ (𝟙 K) z₁) := by
    rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
  have hres_sw : HEq ((pshSwanIdFam (BI.fam.atPoint σ a)
        (BI.fam.atPointElem σ a (fI.1 σ a)) (BI.fam.atPointElem σ a (gI.1 σ a))).restr τ (𝟙 K)
        (cubicalFunextHFib B f g hf hg h hh γ σ a))
      (cubicalFunextHFib B f g hf hg h hh γ (τ ≫ σ) (AI.fam.restr τ σ a)) := by
    dsimp only [cubicalFunextHFib]
    exact (haux_r _ _ (by
      have h1 : (h_unlam.app (op K) (fibUAtExtPt (A := A) γ σ a)).down.1 =
          ((fibUAtId (fibUAtUnLam B f hf) (fibUAtUnLam B g hg)
            (fibUAtUnLam_tp B f hf) (fibUAtUnLam_tp B g hg)).app (op K) (fibUAtExtPt (A := A) γ σ a)).down := rfl
      exact (congrArg FibFam.fam h1).trans (by
        dsimp only [fibUAtId, fibSwanIdFam]
        have hcong : ∀ (F₁ F₂ : HSFam.{0} K) (_ : F₁ = F₂)
            (u₁ v₁ : F₁.fiber (𝟙 K)) (u₂ v₂ : F₂.fiber (𝟙 K))
            (_ : HEq u₁ u₂) (_ : HEq v₁ v₂),
            pshSwanIdFam F₁ u₁ v₁ = pshSwanIdFam F₂ u₂ v₂ := by
          rintro _ _ rfl _ _ _ _ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
        refine hcong _ _ (depFibAt_fam_eq B γ σ a) _ _ _ _ ?_ ?_
        · refine (?_ : HEq _ (fI.1 σ a)).trans (BI.fam.atPointElem_heq σ a (fI.1 σ a)).symm
          dsimp only [fibUAtUnLam]
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          have hfn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality σ.op) γ)
          have hftpI : (f.app I γ).down.1 = fibPiFam AI BI :=
            show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
              congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)
          have hftpK : (f.app (op K) (Γ.map σ.op γ)).down.1 =
              fibPiFam (A.app (op K) (Γ.map σ.op γ)).down (fibUAtDepFibFam B K (Γ.map σ.op γ)) :=
            show ((f ≫ fibUAt.{0, 4}.tp).app (op K) (Γ.map σ.op γ)).down = _ from
              congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op K)) (Γ.map σ.op γ))
          have hsndK : ∀ {p q : Σ X : FibFam.{0} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
            rintro _ _ rfl; rfl
          have hf2 : HEq (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K)) hftpK)
                (f.app (op K) (Γ.map σ.op γ)).down.2)
              ((fibPiFam AI BI).fam.restr σ (𝟙 I.unop) fI) := by
            refine (cast_heq _ _).trans ((hsndK hfn_nat).trans ?_)
            have haux : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
                HEq (X₁.fam.restr σ (𝟙 I.unop) z)
                  (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
              rintro _ _ rfl _; rfl
            exact haux _ _ hftpI (f.app I γ).down.2
          have hval : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
              (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
              (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
              HEq fn₁ fn₂ →
              ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
              HEq (fn₁.1 (𝟙 K) x₁) (fn₂.1 (𝟙 K) x₂) := by
            rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
            cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
          have hAnat : (A.app (op K) (Γ.map σ.op γ)).down = AI.pull σ :=
            congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
          refine (hval _ _ hAnat _ _ (fibUAtDepFibFam_pull B σ γ) _ _ hf2 _ _ (cast_heq _ _)).trans ?_
          dsimp only [fibPiFam, pshPiFam]
          exact cast_heq _ _
        · refine (?_ : HEq _ (gI.1 σ a)).trans (BI.fam.atPointElem_heq σ a (gI.1 σ a)).symm
          dsimp only [fibUAtUnLam]
          refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
          have hgn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (g.naturality σ.op) γ)
          have hgtpI : (g.app I γ).down.1 = fibPiFam AI BI :=
            show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
              congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)
          have hgtpK : (g.app (op K) (Γ.map σ.op γ)).down.1 =
              fibPiFam (A.app (op K) (Γ.map σ.op γ)).down (fibUAtDepFibFam B K (Γ.map σ.op γ)) :=
            show ((g ≫ fibUAt.{0, 4}.tp).app (op K) (Γ.map σ.op γ)).down = _ from
              congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg (op K)) (Γ.map σ.op γ))
          have hsndK : ∀ {p q : Σ X : FibFam.{0} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
            rintro _ _ rfl; rfl
          have hg2 : HEq (cast (congrArg (fun X : FibFam.{0} K => X.fam.fiber (𝟙 K)) hgtpK)
                (g.app (op K) (Γ.map σ.op γ)).down.2)
              ((fibPiFam AI BI).fam.restr σ (𝟙 I.unop) gI) := by
            refine (cast_heq _ _).trans ((hsndK hgn_nat).trans ?_)
            have haux : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
                HEq (X₁.fam.restr σ (𝟙 I.unop) z)
                  (X₂.fam.restr σ (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
              rintro _ _ rfl _; rfl
            exact haux _ _ hgtpI (g.app I γ).down.2
          have hval : ∀ (A₁ A₂ : FibFam.{0} K) (_ : A₁ = A₂)
              (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
              (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 K)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 K)),
              HEq fn₁ fn₂ →
              ∀ (x₁ : A₁.fam.fiber (𝟙 K)) (x₂ : A₂.fam.fiber (𝟙 K)), HEq x₁ x₂ →
              HEq (fn₁.1 (𝟙 K) x₁) (fn₂.1 (𝟙 K) x₂) := by
            rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
            cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
          have hAnat : (A.app (op K) (Γ.map σ.op γ)).down = AI.pull σ :=
            congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ.op) γ)
          refine (hval _ _ hAnat _ _ (fibUAtDepFibFam_pull B σ γ) _ _ hg2 _ _ (cast_heq _ _)).trans ?_
          dsimp only [fibPiFam, pshPiFam]
          exact cast_heq _ _)) _ _ (cast_heq _ _).symm).trans (hres_u.trans (cast_heq _ _).symm)
  have hproj : ∀ (F₁ F₂ : HSFam.{0} L) (_ : F₁ = F₂)
      (u₁ v₁ : F₁.fiber (𝟙 L)) (u₂ v₂ : F₂.fiber (𝟙 L))
      (_ : HEq u₁ u₂) (_ : HEq v₁ v₂)
      (s₁ : SwanIdElem F₁ u₁ v₁ (𝟙 L)) (s₂ : SwanIdElem F₂ u₂ v₂ (𝟙 L)),
      HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
    rintro _ _ rfl _ _ _ _ hu hv _ _ hs
    cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; rfl
  let F := BI.fam.atPoint σ a
  let fu := BI.fam.atPointElem σ a (fI.1 σ a)
  let gu := BI.fam.atPointElem σ a (gI.1 σ a)
  let sw_cast : SwanIdElem (F.pull τ) (F.restr τ (𝟙 K) fu) (F.restr τ (𝟙 K) gu) (𝟙 L) :=
    cast (congrArg (fun X : HSFam.{0} L => X.fiber (𝟙 L)) (pull_pshSwanIdFam τ F fu gu))
      ((pshSwanIdFam F fu gu).restr τ (𝟙 K) (cubicalFunextHFib B f g hf hg h hh γ σ a))
  have hpair2 := (swanIdElem_pull_heq_iff τ F fu gu (𝟙 L) _ sw_cast).mp (cast_heq _ _).symm
  have h1 : HEq (BI.fam.restr (cubeLift τ) ((CubeCat.wk K ≫ 𝟙 K) ≫ σ)
      (cubicalFunextHFib B f g hf hg h hh γ σ a).1.1.1) sw_cast.1.1.1 :=
    (cast_heq _ _).symm.trans (pshPathFam_restr_val_heq τ rfl HEq.rfl HEq.rfl
      (cubicalFunextHFib B f g hf hg h hh γ σ a).1.1 sw_cast.1.1 hpair2.1)
  have hF_eq : F.pull τ = BI.fam.atPoint (τ ≫ σ) (AI.fam.restr τ σ a) :=
    BI.fam.atPoint_pull τ σ a
  have hf_heq : HEq (F.restr τ (𝟙 K) fu) (BI.fam.atPointElem (τ ≫ σ) (AI.fam.restr τ σ a) (fI.1 (τ ≫ σ) (AI.fam.restr τ σ a))) := by
    dsimp only [F, DepHSFam.atPoint]
    refine (cast_heq _ _).trans ?_
    have haux_e : ∀ (g₁ g₂ : K ⟶ I.unop) (_ : g₁ = g₂) (x₁ : AI.fam.fiber g₁) (x₂ : AI.fam.fiber g₂)
        (_ : HEq x₁ x₂) (y₁ : BI.fam.fiber g₁ x₁) (y₂ : BI.fam.fiber g₂ x₂),
        HEq y₁ y₂ → HEq (BI.fam.restr τ g₁ y₁) (BI.fam.restr τ g₂ y₂) := by
      rintro _ _ rfl _ _ hx _ _ hy; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact (haux_e _ _ (Category.id_comp σ) _ _ (heq_of_eq (AI.fam.restr_id σ a)) _ _
      (BI.fam.atPointElem_heq σ a (fI.1 σ a))).trans
      ((fI.2 τ σ a).trans (BI.fam.atPointElem_heq (τ ≫ σ) (AI.fam.restr τ σ a) _).symm)
  have hg_heq : HEq (F.restr τ (𝟙 K) gu) (BI.fam.atPointElem (τ ≫ σ) (AI.fam.restr τ σ a) (gI.1 (τ ≫ σ) (AI.fam.restr τ σ a))) := by
    dsimp only [F, DepHSFam.atPoint]
    refine (cast_heq _ _).trans ?_
    have haux_e : ∀ (g₁ g₂ : K ⟶ I.unop) (_ : g₁ = g₂) (x₁ : AI.fam.fiber g₁) (x₂ : AI.fam.fiber g₂)
        (_ : HEq x₁ x₂) (y₁ : BI.fam.fiber g₁ x₁) (y₂ : BI.fam.fiber g₂ x₂),
        HEq y₁ y₂ → HEq (BI.fam.restr τ g₁ y₁) (BI.fam.restr τ g₂ y₂) := by
      rintro _ _ rfl _ _ hx _ _ hy; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact (haux_e _ _ (Category.id_comp σ) _ _ (heq_of_eq (AI.fam.restr_id σ a)) _ _
      (BI.fam.atPointElem_heq σ a (gI.1 σ a))).trans
      ((gI.2 τ σ a).trans (BI.fam.atPointElem_heq (τ ≫ σ) (AI.fam.restr τ σ a) _).symm)
  exact h1.trans (hproj _ _ hF_eq _ _ _ _ hf_heq hg_heq sw_cast _
    ((cast_heq _ _).trans hres_sw))

set_option maxHeartbeats 400000 in
/-- Semantic cubical function extensionality term:
    given `h : Γ ⊢ ∀ (a : A), Id (B a) (f a) (g a)`, produces `Γ ⊢ Id (Π A B) f g` in `fibUAt.{0, 4}`! -/
def cubicalFunextTerm {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f g : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (hg : g ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (h : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hh : h ≫ fibUAt.{0, 4}.tp = ptwiseIdTy B f g hf hg) :
    Γ ⟶ fibUAt.{0, 4}.Tm where
  app I := TypeCat.ofHom fun γ =>
    let AI := (A.app I γ).down
    let BI := fibUAtDepFibFam B I.unop γ
    let fI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
        (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)))
        (f.app I γ).down.2
    let gI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
        (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)))
        (g.app I γ).down.2
    ULift.up ⟨fibSwanIdFam (fibPiFam AI BI) fI gI,
      funextSwan AI BI fI gI (cubicalFunextHFib B f g hf hg h hh γ)
        (cubicalFunextHNat B f g hf hg h hh γ)⟩
  naturality I J r := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    have hty : ((fibUAtId f g hf hg).app J (Γ.map r γ)).down =
        ((fibUAtId f g hf hg).app I γ).down.pull r.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom ((fibUAtId f g hf hg).naturality r) γ)
    refine Sigma.ext hty ?_
    let AI := (A.app I γ).down
    let BI := fibUAtDepFibFam B I.unop γ
    let AJ := (A.app J (Γ.map r γ)).down
    let BJ := fibUAtDepFibFam B J.unop (Γ.map r γ)
    have hA : AJ = AI.pull r.unop := congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality r) γ)
    have hB : HEq BJ (BI.pull r.unop) := fibUAtDepFibFam_pull B r.unop γ
    have hfn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality r) γ)
    have hgn_nat := congrArg ULift.down (ConcreteCategory.congr_hom (g.naturality r) γ)
    have hsnd : ∀ {p q : Σ X : FibFam.{0} J.unop, X.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have haux_f : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
        HEq (X₁.fam.restr r.unop (𝟙 I.unop) z)
          (X₂.fam.restr r.unop (𝟙 I.unop) (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
      rintro _ _ rfl _; rfl
    let fI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
        (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ))) (f.app I γ).down.2
    let gI : (fibPiFam AI BI).fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun X : FibFam.{0} I.unop => X.fam.fiber (𝟙 I.unop))
        (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ))) (g.app I γ).down.2
    let fJ : (fibPiFam AJ BJ).fam.fiber (𝟙 J.unop) :=
      cast (congrArg (fun X : FibFam.{0} J.unop => X.fam.fiber (𝟙 J.unop))
        (show ((f ≫ fibUAt.{0, 4}.tp).app J (Γ.map r γ)).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf J) (Γ.map r γ)))) (f.app J (Γ.map r γ)).down.2
    let gJ : (fibPiFam AJ BJ).fam.fiber (𝟙 J.unop) :=
      cast (congrArg (fun X : FibFam.{0} J.unop => X.fam.fiber (𝟙 J.unop))
        (show ((g ≫ fibUAt.{0, 4}.tp).app J (Γ.map r γ)).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg J) (Γ.map r γ)))) (g.app J (Γ.map r γ)).down.2
    have hf_eq : HEq fJ ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI) :=
      (cast_heq _ _).trans ((hsnd hfn_nat).trans (haux_f _ _
        (show ((f ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf I) γ)) _))
    have hg_eq : HEq gJ ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI) :=
      (cast_heq _ _).trans ((hsnd hgn_nat).trans (haux_f _ _
        (show ((g ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hg I) γ)) _))
    have hsw_ext : ∀ (A₁ A₂ : FibFam.{0} J.unop) (_ : A₁ = A₂)
        (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
        (f₁ g₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop))
        (f₂ g₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop))
        (_ : HEq f₁ f₂) (_ : HEq g₁ g₂)
        (s₁ : SwanIdElem (fibPiFam A₁ B₁).fam f₁ g₁ (𝟙 J.unop))
        (s₂ : SwanIdElem (fibPiFam A₂ B₂).fam f₂ g₂ (𝟙 J.unop)),
        (∀ {K : CubeCat} (τ : K ⟶ CubeCat.prod J.unop CubeCat.one)
          (a₁ : A₁.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop))
          (a₂ : A₂.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop)),
          HEq a₁ a₂ → HEq (s₁.1.1.1.1 τ a₁) (s₂.1.1.1.1 τ a₂)) →
        s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ hB' _ _ _ _ hf' hg' s₁ s₂ hval hcof
      cases eq_of_heq hB'; cases eq_of_heq hf'; cases eq_of_heq hg'
      exact heq_of_eq (SwanIdElem.ext
        (Subtype.ext (funext fun K => funext fun τ => funext fun a => eq_of_heq (hval τ a a HEq.rfl))) hcof)
    have hpull_eq : ((fibSwanIdFam (fibPiFam AI BI) fI gI).pull r.unop).fam =
        pshSwanIdFam ((fibPiFam AI BI).fam.pull r.unop)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI) :=
      (pull_pshSwanIdFam r.unop (fibPiFam AI BI).fam fI gI).symm
    let swI := funextSwan AI BI fI gI (cubicalFunextHFib B f g hf hg h hh γ) (cubicalFunextHNat B f g hf hg h hh γ)
    let rhs_pull : SwanIdElem ((fibPiFam AI BI).fam.pull r.unop)
        ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI)
        ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI) (𝟙 J.unop) :=
      cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hpull_eq)
        ((fibSwanIdFam (fibPiFam AI BI) fI gI).fam.restr r.unop (𝟙 I.unop) swI)
    have hpi_pull_eq : (fibPiFam AI BI).fam.pull r.unop =
        (fibPiFam (AI.pull r.unop) (BI.pull r.unop)).fam :=
      congrArg FibFam.fam (fibPiFam_pull r.unop AI BI)
    have hsw_pi_eq : pshSwanIdFam ((fibPiFam AI BI).fam.pull r.unop)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI) =
        pshSwanIdFam (fibPiFam (AI.pull r.unop) (BI.pull r.unop)).fam
          (cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hpi_pull_eq)
            ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI))
          (cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hpi_pull_eq)
            ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI)) := by
      have hcong : ∀ (F₁ F₂ : HSFam.{0} J.unop) (_ : F₁ = F₂)
          (u₁ v₁ : F₁.fiber (𝟙 J.unop)) (u₂ v₂ : F₂.fiber (𝟙 J.unop))
          (_ : HEq u₁ u₂) (_ : HEq v₁ v₂),
          pshSwanIdFam F₁ u₁ v₁ = pshSwanIdFam F₂ u₂ v₂ := by
        rintro _ _ rfl _ _ _ _ hu hv; cases eq_of_heq hu; cases eq_of_heq hv; rfl
      exact hcong _ _ hpi_pull_eq _ _ _ _ (cast_heq _ _).symm (cast_heq _ _).symm
    let rhs_cast : SwanIdElem (fibPiFam (AI.pull r.unop) (BI.pull r.unop)).fam
        (cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hpi_pull_eq)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) fI))
        (cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hpi_pull_eq)
          ((fibPiFam AI BI).fam.restr r.unop (𝟙 I.unop) gI)) (𝟙 J.unop) :=
      cast (congrArg (fun F : HSFam.{0} J.unop => F.fiber (𝟙 J.unop)) hsw_pi_eq) rhs_pull
    change HEq (funextSwan AJ BJ fJ gJ (cubicalFunextHFib B f g hf hg h hh (Γ.map r γ))
          (cubicalFunextHNat B f g hf hg h hh (Γ.map r γ)))
        ((fibSwanIdFam (fibPiFam AI BI) fI gI).fam.restr r.unop (𝟙 I.unop) swI)
    refine (?_ : HEq _ rhs_cast).trans ((cast_heq _ _).trans (cast_heq _ _))
    refine hsw_ext AJ (AI.pull r.unop) hA BJ (BI.pull r.unop) hB fJ gJ _ _
      (hf_eq.trans (cast_heq _ _).symm) (hg_eq.trans (cast_heq _ _).symm) _ rhs_cast ?_ ?_
    · intro K τ a₁ a₂ ha
      have hrhs_p := (swanIdElem_pull_heq_iff r.unop (fibPiFam AI BI).fam fI gI (𝟙 J.unop)
        ((fibSwanIdFam (fibPiFam AI BI) fI gI).fam.restr r.unop (𝟙 I.unop) swI) rhs_pull).mp (cast_heq _ _).symm
      have hrhs_cast_p : HEq rhs_cast.1.1.1 rhs_pull.1.1.1 := by
        have hproj_s : ∀ (F₁ F₂ : HSFam.{0} J.unop) (_ : F₁ = F₂)
            (u₁ v₁ : F₁.fiber (𝟙 J.unop)) (u₂ v₂ : F₂.fiber (𝟙 J.unop))
            (_ : HEq u₁ u₂) (_ : HEq v₁ v₂)
            (s₁ : SwanIdElem F₁ u₁ v₁ (𝟙 J.unop)) (s₂ : SwanIdElem F₂ u₂ v₂ (𝟙 J.unop)),
            HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
          rintro _ _ rfl _ _ _ _ hu hv _ _ hs; cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; rfl
        exact hproj_s _ _ hpi_pull_eq.symm _ _ _ _ (cast_heq _ _) (cast_heq _ _) rhs_cast rhs_pull (cast_heq _ _)
      have hrhs_fn : HEq rhs_cast.1.1.1
          ((fibPiFam AI BI).fam.restr (cubeLift r.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) swI.1.1.1) :=
        hrhs_cast_p.trans (pshPathFam_restr_val_heq r.unop rfl HEq.rfl HEq.rfl swI.1.1 rhs_pull.1.1 hrhs_p.1).symm
      let a₂' : AI.fam.fiber ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) :=
        cast (congrArg AI.fam.fiber (by simp only [Category.comp_id, Category.assoc, cubeLift_wk])) a₂
      have hrhs_ev : HEq (rhs_cast.1.1.1.1 τ a₂) (swI.1.1.1.1 (τ ≫ cubeLift r.unop) a₂') := by
        have hcast_ev : ∀ (g₁ g₂ : CubeCat.prod J.unop CubeCat.one ⟶ I.unop) (_ : g₁ = g₂)
            (u₁ : (fibPiFam AI BI).fam.fiber g₁) (u₂ : (fibPiFam AI BI).fam.fiber g₂) (_ : HEq u₁ u₂)
            (x₁ : AI.fam.fiber (τ ≫ g₁)) (x₂ : AI.fam.fiber (τ ≫ g₂)),
            HEq x₁ x₂ → HEq (u₁.1 τ x₁) (u₂.1 τ x₂) := by
          rintro _ _ rfl _ _ hu _ _ hx; cases eq_of_heq hu; cases eq_of_heq hx; rfl
        have hstep := hcast_ev ((CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ r.unop)
          (cubeLift r.unop ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop)
          (by simp only [Category.comp_id, cubeLift_wk])
          rhs_cast.1.1.1 ((fibPiFam AI BI).fam.restr (cubeLift r.unop) (CubeCat.wk I.unop ≫ 𝟙 I.unop) swI.1.1.1)
          hrhs_fn a₂ (cast (congrArg AI.fam.fiber (by simp only [Category.comp_id, Category.assoc, cubeLift_wk])) a₂)
          (cast_heq _ _).symm
        refine hstep.trans ?_
        dsimp only [fibPiFam, pshPiFam]
        exact cast_heq _ _
      refine (?_ : HEq _ _).trans hrhs_ev.symm
      dsimp only [swI, funextSwan, pathToSwan, funextPath]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hsec_eq : CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd J.unop CubeCat.one) =
          CubeCat.pair (𝟙 K) ((τ ≫ cubeLift r.unop) ≫ CubeCat.snd I.unop CubeCat.one) := by
        congr 1
        rw [Category.assoc]
        have hsndL : cubeLift r.unop ≫ CubeCat.snd I.unop CubeCat.one = CubeCat.snd J.unop CubeCat.one := CubeCat.pair_snd ..
        rw [hsndL]
      have hpt_eq : fibUAtExtPt (A := A) (Γ.map r γ) (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁ =
          fibUAtExtPt (A := A) γ ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂' := by
        dsimp only [fibUAtExtPt]
        have hγ : Γ.map (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop).op (Γ.map r γ) =
            Γ.map ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop).op γ := by
          have hm : (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ r.unop = (τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop := by
            simp only [Category.comp_id, Category.assoc, cubeLift_wk]
          rw [← hm]
          exact (ConcreteCategory.congr_hom (Γ.map_comp r (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop).op) γ).symm
        exact Sigma.ext hγ ((cast_heq _ _).trans (ha.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
      have hB_K : BJ.fam.atPoint (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁ =
          BI.fam.atPoint ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂' :=
        (depFibAt_fam_eq B (Γ.map r γ) (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁).symm.trans
          ((congrArg (fun p => (B.app (op K) p).down.fam) hpt_eq).trans
            (depFibAt_fam_eq B γ ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂'))
      have hrestr_eq : ∀ (F₁ F₂ : HSFam.{0} K) (_ : F₁ = F₂)
          (s₁ s₂ : K ⟶ CubeCat.prod K CubeCat.one) (_ : s₁ = s₂)
          (z₁ : F₁.fiber (CubeCat.wk K ≫ 𝟙 K)) (z₂ : F₂.fiber (CubeCat.wk K ≫ 𝟙 K)),
          HEq z₁ z₂ → HEq (F₁.restr s₁ (CubeCat.wk K ≫ 𝟙 K) z₁) (F₂.restr s₂ (CubeCat.wk K ≫ 𝟙 K) z₂) := by
        rintro _ _ rfl _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
      have hrestr_step : HEq
          ((BJ.fam.atPoint (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁).restr
            (CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd J.unop CubeCat.one)) (CubeCat.wk K ≫ 𝟙 K)
            (cubicalFunextHFib B f g hf hg h hh (Γ.map r γ) (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁).1.1.1)
          ((BI.fam.atPoint ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂').restr
            (CubeCat.pair (𝟙 K) ((τ ≫ cubeLift r.unop) ≫ CubeCat.snd I.unop CubeCat.one)) (CubeCat.wk K ≫ 𝟙 K)
            (cubicalFunextHFib B f g hf hg h hh γ ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂').1.1.1) := by
        refine hrestr_eq _ _ hB_K _ _ hsec_eq _ _ ?_
        have hproj : ∀ (F₁ F₂ : HSFam.{0} K) (_ : F₁ = F₂)
            (u₁ v₁ : F₁.fiber (𝟙 K)) (u₂ v₂ : F₂.fiber (𝟙 K))
            (_ : HEq u₁ u₂) (_ : HEq v₁ v₂)
            (s₁ : SwanIdElem F₁ u₁ v₁ (𝟙 K)) (s₂ : SwanIdElem F₂ u₂ v₂ (𝟙 K)),
            HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
          rintro _ _ rfl _ _ _ _ hu hv _ _ hs
          cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; rfl
        have hsw_eq : HEq
            (cubicalFunextHFib B f g hf hg h hh (Γ.map r γ) (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁)
            (cubicalFunextHFib B f g hf hg h hh γ ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂') := by
          dsimp only [cubicalFunextHFib]
          refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          rw [hpt_eq]
        have hf_K : HEq (BJ.fam.atPointElem (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁
              (fJ.1 (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁))
            (BI.fam.atPointElem ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂'
              (fI.1 ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂')) := by
          refine (BJ.fam.atPointElem_heq _ _ _).trans ((?_ : HEq _ _).trans (BI.fam.atPointElem_heq _ _ _).symm)
          have hval : ∀ (A₁ A₂ : FibFam.{0} J.unop) (_ : A₁ = A₂)
              (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
              (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
              HEq fn₁ fn₂ →
              ∀ (x₁ : A₁.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop))
                (x₂ : A₂.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop)), HEq x₁ x₂ →
              HEq (fn₁.1 _ x₁) (fn₂.1 _ x₂) := by
            rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
            cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
          refine (hval _ _ hA _ _ hB _ _ hf_eq _ _ ha).trans ?_
          dsimp only [fibPiFam, pshPiFam]
          refine (cast_heq _ _).trans ?_
          have haux_ev : ∀ (σ₁ σ₂ : K ⟶ I.unop) (_ : σ₁ = σ₂) (x₁ : AI.fam.fiber σ₁) (x₂ : AI.fam.fiber σ₂),
              HEq x₁ x₂ → HEq (fI.1 σ₁ x₁) (fI.1 σ₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact haux_ev _ _ (by
            change (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ r.unop = _
            simp only [Category.comp_id, Category.assoc, cubeLift_wk]) _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
        have hg_K : HEq (BJ.fam.atPointElem (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁
              (gJ.1 (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) a₁))
            (BI.fam.atPointElem ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂'
              (gI.1 ((τ ≫ cubeLift r.unop) ≫ CubeCat.wk I.unop ≫ 𝟙 I.unop) a₂')) := by
          refine (BJ.fam.atPointElem_heq _ _ _).trans ((?_ : HEq _ _).trans (BI.fam.atPointElem_heq _ _ _).symm)
          have hval : ∀ (A₁ A₂ : FibFam.{0} J.unop) (_ : A₁ = A₂)
              (B₁ : DepFibFam.{0} A₁) (B₂ : DepFibFam.{0} A₂) (_ : HEq B₁ B₂)
              (fn₁ : (fibPiFam A₁ B₁).fam.fiber (𝟙 J.unop)) (fn₂ : (fibPiFam A₂ B₂).fam.fiber (𝟙 J.unop)),
              HEq fn₁ fn₂ →
              ∀ (x₁ : A₁.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop))
                (x₂ : A₂.fam.fiber (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop)), HEq x₁ x₂ →
              HEq (fn₁.1 _ x₁) (fn₂.1 _ x₂) := by
            rintro _ _ rfl _ _ hB' _ _ hfn _ _ hx
            cases eq_of_heq hB'; cases eq_of_heq hfn; cases eq_of_heq hx; rfl
          refine (hval _ _ hA _ _ hB _ _ hg_eq _ _ ha).trans ?_
          dsimp only [fibPiFam, pshPiFam]
          refine (cast_heq _ _).trans ?_
          have haux_ev : ∀ (σ₁ σ₂ : K ⟶ I.unop) (_ : σ₁ = σ₂) (x₁ : AI.fam.fiber σ₁) (x₂ : AI.fam.fiber σ₂),
              HEq x₁ x₂ → HEq (gI.1 σ₁ x₁) (gI.1 σ₂ x₂) := by
            rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
          exact haux_ev _ _ (by
            change (τ ≫ CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ r.unop = _
            simp only [Category.comp_id, Category.assoc, cubeLift_wk]) _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
        exact hproj _ _ hB_K _ _ _ _ hf_K hg_K _ _ hsw_eq
      dsimp only [DepHSFam.atPoint] at hrestr_step
      exact (cast_heq _ _).symm.trans (hrestr_step.trans (cast_heq _ _))
    · have hrhs_p := (swanIdElem_pull_heq_iff r.unop (fibPiFam AI BI).fam fI gI (𝟙 J.unop)
        ((fibSwanIdFam (fibPiFam AI BI) fI gI).fam.restr r.unop (𝟙 I.unop) swI) rhs_pull).mp (cast_heq _ _).symm
      have hcof_cast : rhs_cast.1.2 = rhs_pull.1.2 := by
        have hproj_c : ∀ (F₁ F₂ : HSFam.{0} J.unop) (_ : F₁ = F₂)
            (u₁ v₁ : F₁.fiber (𝟙 J.unop)) (u₂ v₂ : F₂.fiber (𝟙 J.unop))
            (_ : HEq u₁ u₂) (_ : HEq v₁ v₂)
            (s₁ : SwanIdElem F₁ u₁ v₁ (𝟙 J.unop)) (s₂ : SwanIdElem F₂ u₂ v₂ (𝟙 J.unop)),
            HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
          rintro _ _ rfl _ _ _ _ hu hv _ _ hs; cases eq_of_heq hu; cases eq_of_heq hv; cases eq_of_heq hs; rfl
        exact hproj_c _ _ hpi_pull_eq.symm _ _ _ _ (cast_heq _ _) (cast_heq _ _) rhs_cast rhs_pull (cast_heq _ _)
      rw [hcof_cast, ← hrhs_p.2]
      ext ρ; rfl

theorem cubicalFunextTerm_tp {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f g : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (hg : g ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    (h : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hh : h ≫ fibUAt.{0, 4}.tp = ptwiseIdTy B f g hf hg) :
    cubicalFunextTerm B f g hf hg h hh ≫ fibUAt.{0, 4}.tp = fibUAtId f g hf hg := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

end CubicalFunext

end

end Cubical
