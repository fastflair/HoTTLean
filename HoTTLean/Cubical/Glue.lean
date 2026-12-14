module

public import HoTTLean.Cubical.Equiv

/-!
# CCHM Glue Types & Kan Composition (`HoTTLean.Cubical.Glue`)

Implements Cohen–Coquand–Huber–Mörtberg (CCHM) `Glue` types over a fibrant family
`B : FibFam.{u} I` and face `φ : Face I.dim`:

1. `PartialFiber.union` — gluing two compatible partial homotopy fibers on `φ` and `ψ`
   into one on `φ ∨ ψ` (using `Face.holds_or_iff` primality).
2. `GlueData B φ` — partial fibrant family `T` over `φ` together with a natural
   `CubicalEquiv`-style fiber-extension structure `e : T ≃ B|_φ`.
3. `GlueElem D g`, `pshGlueFam D` — quotient-free presheaf of glued elements
   `(b : B, t : T|_φ, coh : e(t) = b|_φ)` with strict `unglue` and `glue` maps
   and canonical isomorphism `Glue ≅ T` on `φ`.
4. `pshGlueFam_comp`, `fibGlueFam` — the full 5-step CCHM Kan composition structure
   for `Glue` using `Face.forallOne` (`∀ i. φ`), `CompStruct.fill`, and `e.extend`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Cubical

/-- Helper: `Face.subst` functoriality typed directly on `CubeCat` morphisms. -/
private theorem face_subst_comp {L K J : CubeCat} (σ : L ⟶ K) (τ : K ⟶ J) (φ : Face J.dim) :
    Face.subst σ (Face.subst τ φ) = Face.subst (σ ≫ τ) φ :=
  Face.subst_comp σ τ φ

private theorem face_subst_id {J : CubeCat} (φ : Face J.dim) :
    Face.subst (𝟙 J) φ = φ :=
  Face.subst_id φ

private theorem holds_face0_eq0 (K : CubeCat) :
    (Face.eq0 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face0 K) := by
  rw [Face.holds, Face.eq_top_iff_mid]
  change decide (K3.eval (CubeCat.snd K CubeCat.one 0) (fun i => K3.eval (CubeCat.face0 K i) (fun _ => .mid)) = .bot) = true
  rw [← K3.eval_subst (σ := CubeCat.face0 K)]
  have hp : FreeDM.subst (CubeCat.face0 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.bot :=
    congrFun (CubeCat.pair_snd (𝟙 K) (fun _ => FreeDM.bot)) 0
  rw [hp]; rfl

private theorem holds_face1_eq1 (K : CubeCat) :
    (Face.eq1 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face1 K) := by
  rw [Face.holds, Face.eq_top_iff_mid]
  change decide (K3.eval (CubeCat.snd K CubeCat.one 0) (fun i => K3.eval (CubeCat.face1 K i) (fun _ => .mid)) = .top) = true
  rw [← K3.eval_subst (σ := CubeCat.face1 K)]
  have hp : FreeDM.subst (CubeCat.face1 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.top :=
    congrFun (CubeCat.pair_snd (𝟙 K) (fun _ => FreeDM.top)) 0
  rw [hp]; rfl

private theorem not_holds_face1_eq0 (K : CubeCat) :
    ¬ (Face.eq0 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face1 K) := by
  intro h
  rw [Face.holds, Face.eq_top_iff_mid] at h
  change decide (K3.eval (CubeCat.snd K CubeCat.one 0) (fun i => K3.eval (CubeCat.face1 K i) (fun _ => .mid)) = .bot) = true at h
  rw [← K3.eval_subst (σ := CubeCat.face1 K)] at h
  have hp : FreeDM.subst (CubeCat.face1 K) (CubeCat.snd K CubeCat.one 0) = FreeDM.top :=
    congrFun (CubeCat.pair_snd (𝟙 K) (fun _ => FreeDM.top)) 0
  rw [hp] at h; cases h

/-! ## 1. Gluing Partial Homotopy Fibers (`PartialFiber.union`) -/

namespace PartialFiber

/-- Glue two compatible partial homotopy fibers on `φ` and `ψ` into one on `φ ∨ ψ`. -/
def union {I : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ I} {b : B.fiber g} {φ ψ : Face J.dim}
    (u : PartialFiber A B f g b φ) (v : PartialFiber A B f g b ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ),
      u.val σ hφ = v.val σ hψ) :
    PartialFiber A B f g b (Face.or φ ψ) where
  val {K} σ hσ :=
    if hφ : (Face.subst σ φ).1 (fun _ => .mid) = true then
      u.val σ ((Face.eq_top_iff_mid _).mpr hφ)
    else
      v.val σ (by
        rcases (Face.holds_or_iff φ ψ σ).mp hσ with h1 | h2
        · exact False.elim (hφ ((Face.eq_top_iff_mid _).mp h1))
        · exact h2)
  nat {L K} h σ hσ := by
    by_cases hφ : (Face.subst σ φ).1 (fun _ => .mid) = true
    · have hφ' : φ.holds σ := (Face.eq_top_iff_mid _).mpr hφ
      have hφh : (Face.subst (h ≫ σ) φ).1 (fun _ => .mid) = true :=
        (Face.eq_top_iff_mid _).mp (Face.holds_comp h hφ')
      simp only [hφ, hφh, ↓reduceDIte]
      exact u.nat h σ hφ'
    · have hψ' : ψ.holds σ := by
        rcases (Face.holds_or_iff φ ψ σ).mp hσ with h1 | h2
        · exact False.elim (hφ ((Face.eq_top_iff_mid _).mp h1))
        · exact h2
      by_cases hφh : (Face.subst (h ≫ σ) φ).1 (fun _ => .mid) = true
      · simp only [hφ, hφh, ↓reduceDIte]
        exact (v.nat h σ hψ').trans
          (heq_of_eq (hcompat (h ≫ σ) ((Face.eq_top_iff_mid _).mpr hφh) (Face.holds_comp h hψ')).symm)
      · simp only [hφ, hφh]
        exact v.nat h σ hψ'

theorem union_left {I : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ I} {b : B.fiber g} {φ ψ : Face J.dim}
    (u : PartialFiber A B f g b φ) (v : PartialFiber A B f g b ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ),
      u.val σ hφ = v.val σ hψ)
    {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) :
    (union u v hcompat).val σ ((Face.holds_or_iff φ ψ σ).mpr (Or.inl hφ)) = u.val σ hφ := by
  dsimp only [union]
  simp [(Face.eq_top_iff_mid _).mp hφ]

theorem union_right {I : CubeCat} {A B : HSFam.{u} I} {f : FamMap A B}
    {J : CubeCat} {g : J ⟶ I} {b : B.fiber g} {φ ψ : Face J.dim}
    (u : PartialFiber A B f g b φ) (v : PartialFiber A B f g b ψ)
    (hcompat : ∀ {K : CubeCat} (σ : K ⟶ J) (hφ : φ.holds σ) (hψ : ψ.holds σ),
      u.val σ hφ = v.val σ hψ)
    {K : CubeCat} (σ : K ⟶ J) (hψ : ψ.holds σ) :
    (union u v hcompat).val σ ((Face.holds_or_iff φ ψ σ).mpr (Or.inr hψ)) = v.val σ hψ := by
  dsimp only [union]
  by_cases hφ : (Face.subst σ φ).1 (fun _ => .mid) = true
  · simp [hφ]; exact hcompat σ ((Face.eq_top_iff_mid _).mpr hφ) hψ
  · simp [hφ]

end PartialFiber

/-! ## 2. Partial Fibrant Family & Glue Data `GlueData` -/

/-- A partial Hofmann–Streicher family over `I` defined on a face `φ : Face I.dim`,
    packaged together with fiberwise Kan composition and a natural equivalence to `B|_φ`. -/
structure GlueData {I : CubeCat} (B : FibFam.{u} I) (φ : Face I.dim) : Type (u + 1) where
  tfiber : ∀ {J : CubeCat} (g : J ⟶ I), φ.holds g → Type u
  trestr : ∀ {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g),
    tfiber g h → tfiber (σ ≫ g) (Face.holds_comp σ h)
  trestr_id : ∀ {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) (x : tfiber g h),
    trestr (𝟙 J) g h x = x
  trestr_comp : ∀ {L K J : CubeCat} (τ : L ⟶ K) (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g)
    (x : tfiber g h),
    trestr (τ ≫ σ) g h x = trestr τ (σ ≫ g) (Face.holds_comp σ h) (trestr σ g h x)
  tcomp : ∀ {J : CubeCat} (g : J ⟶ I) (h : φ.holds g),
    CompStruct (I := J)
      { fiber := fun {K} σ => tfiber (σ ≫ g) (Face.holds_comp σ h)
        restr := fun τ σ x => trestr τ (σ ≫ g) (Face.holds_comp σ h) x
        restr_id := fun σ x => trestr_id (σ ≫ g) (Face.holds_comp σ h) x
        restr_comp := fun τ₁ τ₂ σ x => trestr_comp τ₁ τ₂ (σ ≫ g) (Face.holds_comp σ h) x }
  tcomp_natural : ∀ {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g),
    (tcomp g h).pull σ = tcomp (σ ≫ g) (Face.holds_comp σ h)
  emap : ∀ {J : CubeCat} (g : J ⟶ I) (h : φ.holds g), tfiber g h → B.fam.fiber g
  emap_restr : ∀ {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g) (x : tfiber g h),
    B.fam.restr σ g (emap g h x) = emap (σ ≫ g) (Face.holds_comp σ h) (trestr σ g h x)
  eextend : ∀ {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) (b : B.fam.fiber g) (ψ : Face J.dim),
    PartialFiber
      { fiber := fun {K} σ => tfiber (σ ≫ g) (Face.holds_comp σ h)
        restr := fun τ σ x => trestr τ (σ ≫ g) (Face.holds_comp σ h) x
        restr_id := fun σ x => trestr_id (σ ≫ g) (Face.holds_comp σ h) x
        restr_comp := fun τ₁ τ₂ σ x => trestr_comp τ₁ τ₂ (σ ≫ g) (Face.holds_comp σ h) x }
      (B.fam.pull g)
      { map := fun σ x => emap (σ ≫ g) (Face.holds_comp σ h) x
        map_restr := fun τ σ x => emap_restr τ (σ ≫ g) (Face.holds_comp σ h) x }
      (𝟙 J) b ψ →
    FiberElem
      { fiber := fun {K} σ => tfiber (σ ≫ g) (Face.holds_comp σ h)
        restr := fun τ σ x => trestr τ (σ ≫ g) (Face.holds_comp σ h) x
        restr_id := fun σ x => trestr_id (σ ≫ g) (Face.holds_comp σ h) x
        restr_comp := fun τ₁ τ₂ σ x => trestr_comp τ₁ τ₂ (σ ≫ g) (Face.holds_comp σ h) x }
      (B.fam.pull g)
      { map := fun σ x => emap (σ ≫ g) (Face.holds_comp σ h) x
        map_restr := fun τ σ x => emap_restr τ (σ ≫ g) (Face.holds_comp σ h) x }
      (𝟙 J) b
  eextend_face : ∀ {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) (b : B.fam.fiber g) (ψ : Face J.dim)
    (u : PartialFiber _ (B.fam.pull g) _ (𝟙 J) b ψ) {K : CubeCat} (σ : K ⟶ J) (hσ : ψ.holds σ),
    (eextend g h b ψ u).restr σ = u.val σ hσ
  eextend_natural : ∀ {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g)
    (b : B.fam.fiber g) (ψ : Face J.dim)
    (u : PartialFiber
      { fiber := fun {M} τ => tfiber (τ ≫ g) (Face.holds_comp τ h)
        restr := fun τ₁ τ₂ x => trestr τ₁ (τ₂ ≫ g) (Face.holds_comp τ₂ h) x
        restr_id := fun τ x => trestr_id (τ ≫ g) (Face.holds_comp τ h) x
        restr_comp := fun τ₁ τ₂ τ₃ x => trestr_comp τ₁ τ₂ (τ₃ ≫ g) (Face.holds_comp τ₃ h) x }
      (B.fam.pull g)
      { map := fun τ x => emap (τ ≫ g) (Face.holds_comp τ h) x
        map_restr := fun τ₁ τ₂ x => emap_restr τ₁ (τ₂ ≫ g) (Face.holds_comp τ₂ h) x }
      (𝟙 J) b ψ),
    let u' : PartialFiber
        { fiber := fun {M} τ => tfiber (τ ≫ σ ≫ g) (Face.holds_comp τ (Face.holds_comp σ h))
          restr := fun τ₁ τ₂ x => trestr τ₁ (τ₂ ≫ σ ≫ g) (Face.holds_comp τ₂ (Face.holds_comp σ h)) x
          restr_id := fun τ x => trestr_id (τ ≫ σ ≫ g) (Face.holds_comp τ (Face.holds_comp σ h)) x
          restr_comp := fun τ₁ τ₂ τ₃ x => trestr_comp τ₁ τ₂ (τ₃ ≫ σ ≫ g) (Face.holds_comp τ₃ (Face.holds_comp σ h)) x }
        (B.fam.pull (σ ≫ g))
        { map := fun τ x => emap (τ ≫ σ ≫ g) (Face.holds_comp τ (Face.holds_comp σ h)) x
          map_restr := fun τ₁ τ₂ x => emap_restr τ₁ (τ₂ ≫ σ ≫ g) (Face.holds_comp τ₂ (Face.holds_comp σ h)) x }
        (𝟙 K) (B.fam.restr σ g b) (Face.subst σ ψ) :=
      { val := fun τ hτ =>
          let x := u.val (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)
          { val := x.val
            path := x.path
            path0 := x.path0
            path1 := x.path1.trans (heq_of_eq (B.fam.restr_comp τ σ g b)) }
        nat := fun {L M} h' τ hτ => by
          have hτh : ψ.holds ((h' ≫ τ) ≫ σ) :=
            (Face.holds_subst_iff ψ σ (h' ≫ τ)).mp (Face.holds_comp h' hτ)
          have hun := u.nat h' (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)
          have hval : HEq (trestr h' ((τ ≫ σ) ≫ g) _ (u.val (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)).val)
              (u.val ((h' ≫ τ) ≫ σ) hτh).val := by
            let Tg : HSFam.{u} J :=
              { fiber := fun {N} ρ => tfiber (ρ ≫ g) (Face.holds_comp ρ h)
                restr := fun ρ₁ ρ₂ x => trestr ρ₁ (ρ₂ ≫ g) (Face.holds_comp ρ₂ h) x
                restr_id := fun ρ x => trestr_id (ρ ≫ g) (Face.holds_comp ρ h) x
                restr_comp := fun ρ₁ ρ₂ ρ₃ x => trestr_comp ρ₁ ρ₂ (ρ₃ ≫ g) (Face.holds_comp ρ₃ h) x }
            let fg : FamMap Tg (B.fam.pull g) :=
              { map := fun ρ x => emap (ρ ≫ g) (Face.holds_comp ρ h) x
                map_restr := fun ρ₁ ρ₂ x => emap_restr ρ₁ (ρ₂ ≫ g) (Face.holds_comp ρ₂ h) x }
            have h1 : ∀ (g₁ g₂ : L ⟶ J), g₁ = g₂ → ∀ (b₁ : B.fam.fiber (g₁ ≫ g)) (b₂ : B.fam.fiber (g₂ ≫ g)),
                HEq b₁ b₂ →
                ∀ (x₁ : FiberElem Tg (B.fam.pull g) fg g₁ b₁) (x₂ : FiberElem Tg (B.fam.pull g) fg g₂ b₂),
                HEq x₁ x₂ → HEq x₁.val x₂.val := by
              rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
            exact h1 _ _ rfl _ _ (heq_of_eq (B.fam.restr_comp h' (τ ≫ σ) g b).symm) _ _ hun
          have hpath : HEq (B.fam.restr (cubeLift h') _ (u.val (τ ≫ σ) ((Face.holds_subst_iff ψ σ τ).mp hτ)).path)
              (u.val ((h' ≫ τ) ≫ σ) hτh).path := by
            let Tg : HSFam.{u} J :=
              { fiber := fun {N} ρ => tfiber (ρ ≫ g) (Face.holds_comp ρ h)
                restr := fun ρ₁ ρ₂ x => trestr ρ₁ (ρ₂ ≫ g) (Face.holds_comp ρ₂ h) x
                restr_id := fun ρ x => trestr_id (ρ ≫ g) (Face.holds_comp ρ h) x
                restr_comp := fun ρ₁ ρ₂ ρ₃ x => trestr_comp ρ₁ ρ₂ (ρ₃ ≫ g) (Face.holds_comp ρ₃ h) x }
            let fg : FamMap Tg (B.fam.pull g) :=
              { map := fun ρ x => emap (ρ ≫ g) (Face.holds_comp ρ h) x
                map_restr := fun ρ₁ ρ₂ x => emap_restr ρ₁ (ρ₂ ≫ g) (Face.holds_comp ρ₂ h) x }
            have h1 : ∀ (g₁ g₂ : L ⟶ J), g₁ = g₂ → ∀ (b₁ : B.fam.fiber (g₁ ≫ g)) (b₂ : B.fam.fiber (g₂ ≫ g)),
                HEq b₁ b₂ →
                ∀ (x₁ : FiberElem Tg (B.fam.pull g) fg g₁ b₁) (x₂ : FiberElem Tg (B.fam.pull g) fg g₂ b₂),
                HEq x₁ x₂ → HEq x₁.path x₂.path := by
              rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
            exact (cast_heq _ _).symm.trans (h1 _ _ rfl _ _ (heq_of_eq (B.fam.restr_comp h' (τ ≫ σ) g b).symm) _ _ hun)
          let Tsg : HSFam.{u} K :=
            { fiber := fun {N} ρ => tfiber (ρ ≫ σ ≫ g) (Face.holds_comp ρ (Face.holds_comp σ h))
              restr := fun ρ₁ ρ₂ x => trestr ρ₁ (ρ₂ ≫ σ ≫ g) (Face.holds_comp ρ₂ (Face.holds_comp σ h)) x
              restr_id := fun ρ x => trestr_id (ρ ≫ σ ≫ g) (Face.holds_comp ρ (Face.holds_comp σ h)) x
              restr_comp := fun ρ₁ ρ₂ ρ₃ x => trestr_comp ρ₁ ρ₂ (ρ₃ ≫ σ ≫ g) (Face.holds_comp ρ₃ (Face.holds_comp σ h)) x }
          let fsg : FamMap Tsg (B.fam.pull (σ ≫ g)) :=
            { map := fun ρ x => emap (ρ ≫ σ ≫ g) (Face.holds_comp ρ (Face.holds_comp σ h)) x
              map_restr := fun ρ₁ ρ₂ x => emap_restr ρ₁ (ρ₂ ≫ σ ≫ g) (Face.holds_comp ρ₂ (Face.holds_comp σ h)) x }
          have h2 : ∀ (b₁ b₂ : B.fam.fiber (h' ≫ τ ≫ σ ≫ g)), b₁ = b₂ →
              ∀ (y₁ : FiberElem Tsg (B.fam.pull (σ ≫ g)) fsg (h' ≫ τ) b₁)
                (y₂ : FiberElem Tsg (B.fam.pull (σ ≫ g)) fsg (h' ≫ τ) b₂),
              y₁.val = y₂.val → y₁.path = y₂.path → HEq y₁ y₂ := by
            rintro _ _ rfl _ _ hv hp; exact heq_of_eq (FiberElem.ext hv hp)
          exact h2 _ _ (B.fam.restr_comp h' τ (σ ≫ g) (B.fam.restr σ g b)).symm _ _
            (eq_of_heq hval) (eq_of_heq ((cast_heq _ _).trans hpath)) }
    ((eextend g h b ψ u).restr σ).val = (eextend (σ ≫ g) (Face.holds_comp σ h) (B.fam.restr σ g b) (Face.subst σ ψ) u').val ∧
    ((eextend g h b ψ u).restr σ).path = (eextend (σ ≫ g) (Face.holds_comp σ h) (B.fam.restr σ g b) (Face.subst σ ψ) u').path

namespace GlueData

/-- The full `HSFam J` extracted from `D : GlueData B φ` on any `g : J ⟶ I` where `φ` holds. -/
def toHSFam {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) : HSFam.{u} J where
  fiber σ := D.tfiber (σ ≫ g) (Face.holds_comp σ h)
  restr τ σ x := D.trestr τ (σ ≫ g) (Face.holds_comp σ h) x
  restr_id σ x := D.trestr_id (σ ≫ g) (Face.holds_comp σ h) x
  restr_comp τ₁ τ₂ σ x := D.trestr_comp τ₁ τ₂ (σ ≫ g) (Face.holds_comp σ h) x

/-- The full `FibFam J` extracted from `D` on `g : J ⟶ I` where `φ` holds. -/
def toFibFam {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) : FibFam.{u} J :=
  ⟨D.toHSFam g h, D.tcomp g h⟩

/-- The `FamMap` `T|_g ⟶ B.pull g` extracted from `D` on `g : J ⟶ I` where `φ` holds. -/
def toFamMap {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {J : CubeCat} (g : J ⟶ I) (h : φ.holds g) : FamMap (D.toHSFam g h) (B.fam.pull g) where
  map σ x := D.emap (σ ≫ g) (Face.holds_comp σ h) x
  map_restr τ σ x := D.emap_restr τ (σ ≫ g) (Face.holds_comp σ h) x

theorem toHSFam_pull {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I) (h : φ.holds g) :
    (D.toHSFam g h).pull σ = D.toHSFam (σ ≫ g) (Face.holds_comp σ h) := rfl

/-- Cast an element of `D.tfiber g₁ h₁` along an equality `hg : g₁ = g₂`. -/
def tcast {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {K : CubeCat} {g₁ g₂ : K ⟶ I} (hg : g₁ = g₂) {h₁ : φ.holds g₁} {h₂ : φ.holds g₂}
    (x : D.tfiber g₁ h₁) : D.tfiber g₂ h₂ := by
  subst hg; exact x

theorem tcast_heq {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)
    {K : CubeCat} {g₁ g₂ : K ⟶ I} (hg : g₁ = g₂) {h₁ : φ.holds g₁} {h₂ : φ.holds g₂}
    (x : D.tfiber g₁ h₁) : HEq (D.tcast hg (h₂ := h₂) x) x := by
  subst hg; rfl

end GlueData

/-! ## 3. The Glue Presheaf `pshGlueFam`, `unglue`, and `glue` -/

/-- An element of `Glue B [φ ↦ (T, e)]` over `g : J ⟶ I`:
    a base element `base : B(g)` together with a coherent partial section `face` of `T`
    over `Face.subst g φ` satisfying `e(face) = base|_φ`. -/
structure GlueElem {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) {J : CubeCat} (g : J ⟶ I) : Type u where
  base : B.fam.fiber g
  face : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds (σ ≫ g)), D.tfiber (σ ≫ g) hσ
  face_nat : ∀ {L K : CubeCat} (τ : L ⟶ K) (σ : K ⟶ J) (hσ : φ.holds (σ ≫ g)),
    D.trestr τ (σ ≫ g) hσ (face σ hσ) = face (τ ≫ σ) (Face.holds_comp τ hσ)
  coh : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds (σ ≫ g)),
    D.emap (σ ≫ g) hσ (face σ hσ) = B.fam.restr σ g base

namespace GlueElem

theorem ext {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    {D : GlueData B φ} {J : CubeCat} {g : J ⟶ I} {x y : GlueElem D g}
    (hb : x.base = y.base)
    (hf : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds (σ ≫ g)), x.face σ hσ = y.face σ hσ) :
    x = y := by
  cases x; cases y; congr
  funext K σ hσ; exact hf σ hσ

/-- Restrict a `GlueElem` along `σ : K ⟶ J`. -/
def restr {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    {D : GlueData B φ} {K J : CubeCat} (σ : K ⟶ J) (g : J ⟶ I)
    (x : GlueElem D g) : GlueElem D (σ ≫ g) where
  base := B.fam.restr σ g x.base
  face τ hτ := x.face (τ ≫ σ) hτ
  face_nat τ₁ τ₂ hτ := x.face_nat τ₁ (τ₂ ≫ σ) hτ
  coh τ hτ := (x.coh (τ ≫ σ) hτ).trans (B.fam.restr_comp τ σ g x.base)

theorem restr_id {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    {D : GlueData B φ} {J : CubeCat} (g : J ⟶ I) (x : GlueElem D g) :
    x.restr (𝟙 J) g = x :=
  ext (B.fam.restr_id g x.base) (fun _ _ => rfl)

theorem restr_comp {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    {D : GlueData B φ} {L K J : CubeCat} (τ : L ⟶ K) (σ : K ⟶ J) (g : J ⟶ I)
    (x : GlueElem D g) :
    x.restr (τ ≫ σ) g = (x.restr σ g).restr τ (σ ≫ g) :=
  ext (B.fam.restr_comp τ σ g x.base) (fun _ _ => rfl)

end GlueElem

/-- The presheaf family `pshGlueFam D : HSFam.{u} I` of `Glue B [φ ↦ (T, e)]`. -/
def pshGlueFam {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) : HSFam.{u} I where
  fiber g := GlueElem D g
  restr σ g x := x.restr σ g
  restr_id g x := x.restr_id g
  restr_comp τ σ g x := x.restr_comp τ σ g

/-- The canonical projection `unglue : Glue B [φ ↦ (T, e)] ⟶ B`. -/
def unglue {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) : FamMap (pshGlueFam D) B.fam where
  map _ x := x.base
  map_restr _ _ _ := rfl

/-- Introduction rule `glue` on a cube `g : J ⟶ I` where `φ` holds:
    any `t : T(g)` produces a `GlueElem` with `base = e(t)` and `face (𝟙 J) = t`. -/
def glueOfFace {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) {J : CubeCat} (g : J ⟶ I) (h : φ.holds g)
    (t : D.tfiber g h) : GlueElem D g where
  base := D.emap g h t
  face σ _ := D.trestr σ g h t
  face_nat τ σ _ := (D.trestr_comp τ σ g h t).symm
  coh σ _ := (D.emap_restr σ g h t).symm

theorem glueOfFace_unglue {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) {J : CubeCat} (g : J ⟶ I) (h : φ.holds g)
    (t : D.tfiber g h) :
    (glueOfFace D g h t).base = D.emap g h t := rfl

theorem glueOfFace_face {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) {J : CubeCat} (g : J ⟶ I) (h : φ.holds g)
    (t : D.tfiber g h) :
    (glueOfFace D g h t).face (𝟙 J) h = t := D.trestr_id g h t

/-- On any `g : J ⟶ I` where `φ` holds, `glueOfFace` and `fun x => x.face (𝟙 J) h`
    are mutual inverses: `Glue|_φ ≅ T`. -/
theorem glueOfFace_eta {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim}
    (D : GlueData B φ) {J : CubeCat} (g : J ⟶ I) (h : φ.holds g)
    (x : GlueElem D g) :
    glueOfFace D g h (x.face (𝟙 J) h) = x := by
  apply GlueElem.ext
  · exact (x.coh (𝟙 J) h).trans (B.fam.restr_id g x.base)
  · intro K σ _
    exact x.face_nat σ (𝟙 J) h

end Cubical

end

/-! ## 4. The 5-Step CCHM Kan Composition for `Glue` -/

section GlueComp

open CategoryTheory
universe u
namespace Cubical

variable {I : CubeCat} {B : FibFam.{u} I} {φ : Face I.dim} (D : GlueData B φ)

/-- Helper: restrict a `Tube (pshGlueFam D) g ψ` to `B.fam` via `unglue`. -/
private def unglueTube {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) : Tube B.fam g ψ where
  val σ hσ := (u.val σ hσ).base
  nat h σ hσ := congrArg GlueElem.base (u.nat h σ hσ)

/-- Helper: if `δ = ∀ i. g*φ` holds on `σ : K ⟶ J`, then `φ` holds on `cubeLift σ ≫ g`. -/
private theorem holds_lift_of_forallOne {K J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) {σ : K ⟶ J}
    (hδ : (Face.forallOne (Face.subst g φ)).holds σ) :
    φ.holds (cubeLift σ ≫ g) :=
  (Face.holds_subst_iff φ g (cubeLift σ)).mp ((Face.holds_forallOne_iff (Face.subst g φ) σ).mp hδ)

/-- Helper: `∀ i. g*φ` implies `(face1 J)* (g*φ)`. -/
private theorem holds_face1_of_forallOne {K J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) {σ : K ⟶ J}
    (hδ : (Face.forallOne (Face.subst g φ)).holds σ) :
    φ.holds (σ ≫ CubeCat.face1 J ≫ g) := by
  have h1 : φ.holds (CubeCat.face1 K ≫ cubeLift σ ≫ g) :=
    Face.holds_comp (CubeCat.face1 K) (holds_lift_of_forallOne g hδ)
  have h2 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  rw [← h2]; exact h1

/-- Step 2 helper: extract the `T`-tube on `K × 1` when `φ` holds on `cubeLift σ ≫ g`. -/
private def step2TTube {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    Tube (D.toHSFam (cubeLift σ ≫ g) hφ_lift) (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ) where
  val {L} τ hτ :=
    have hτ' : (Face.subst (CubeCat.wk J) ψ).holds (τ ≫ cubeLift σ) := by
      have h1 : Face.subst (cubeLift σ) (Face.subst (CubeCat.wk J) ψ) =
          Face.subst (CubeCat.wk K) (Face.subst σ ψ) := by
        rw [face_subst_comp, face_subst_comp]
        exact congrArg (fun t => Face.subst t ψ) (cubeLift_wk σ)
      exact (Face.holds_subst_iff (Face.subst (CubeCat.wk J) ψ) (cubeLift σ) τ).mp
        (by rw [h1]; exact hτ)
    (u.val (τ ≫ cubeLift σ) hτ').face (𝟙 L) (Face.holds_comp τ hφ_lift)
  nat {M L} h τ hτ := by
    have hτ' : (Face.subst (CubeCat.wk J) ψ).holds (τ ≫ cubeLift σ) := by
      have h1 : Face.subst (cubeLift σ) (Face.subst (CubeCat.wk J) ψ) =
          Face.subst (CubeCat.wk K) (Face.subst σ ψ) := by
        rw [face_subst_comp, face_subst_comp]
        exact congrArg (fun t => Face.subst t ψ) (cubeLift_wk σ)
      exact (Face.holds_subst_iff (Face.subst (CubeCat.wk J) ψ) (cubeLift σ) τ).mp
        (by rw [h1]; exact hτ)
    have hun := u.nat h (τ ≫ cubeLift σ) hτ'
    have h1 := (u.val (τ ≫ cubeLift σ) hτ').face_nat h (𝟙 L) (Face.holds_comp τ hφ_lift)
    have h2 : (u.val (τ ≫ cubeLift σ) hτ').face (h ≫ 𝟙 L) (Face.holds_comp h (Face.holds_comp τ hφ_lift)) =
        ((u.val (τ ≫ cubeLift σ) hτ').restr h _).face (𝟙 M) (Face.holds_comp (h ≫ τ) hφ_lift) := rfl
    exact h1.trans (h2.trans (congrArg (fun x => x.face (𝟙 M) (Face.holds_comp (h ≫ τ) hφ_lift)) hun))

/-- Step 2 helper: extract the `T`-base at `face0 K` when `φ` holds on `cubeLift σ ≫ g`. -/
private def step2TBase {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I)
    (a₀ : GlueElem D (CubeCat.face0 J ≫ g)) (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    (D.toHSFam (cubeLift σ ≫ g) hφ_lift).fiber (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) :=
  have h0 : CubeCat.face0 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face0 J ≫ g := by
    rw [← Category.assoc, face0_cubeLift, Category.assoc]
  D.tcast h0.symm (a₀.face σ (by rw [← h0]; exact Face.holds_comp (CubeCat.face0 K) hφ_lift))

/-- Step 2 helper: compatibility of `step2TBase` and `step2TTube` at `face0`. -/
private theorem step2TAgree {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g))
    {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst σ ψ).holds τ) :
    (D.toHSFam (cubeLift σ ≫ g) hφ_lift).restr τ _ (step2TBase D g a₀ σ hφ_lift) =
      (step2TTube D g ψ u σ hφ_lift).at0.val τ hτ := by
  dsimp only [step2TBase, step2TTube, Tube.at0, GlueData.toHSFam]
  have h0 : CubeCat.face0 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face0 J ≫ g := by
    rw [← Category.assoc, face0_cubeLift, Category.assoc]
  have hφ0 : φ.holds (σ ≫ CubeCat.face0 J ≫ g) := by
    rw [← h0]; exact Face.holds_comp (CubeCat.face0 K) hφ_lift
  refine eq_of_heq ?_
  have hcast : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
      (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
      HEq (D.trestr τ g₁ h₁ x₁) (D.trestr τ g₂ h₂ x₂) := by
    rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
  refine (hcast _ _ h0 _ _ _ _ (D.tcast_heq h0.symm _)).trans ?_
  rw [a₀.face_nat τ σ hφ0]
  have hτ_ψ : ψ.holds (τ ≫ σ) := (Face.holds_subst_iff ψ σ τ).mp hτ
  have ha := hagree (τ ≫ σ) hτ_ψ
  have ha_face : a₀.face (τ ≫ σ) (Face.holds_comp τ hφ0) =
      (u.at0.val (τ ≫ σ) hτ_ψ).face (𝟙 L) (Face.holds_comp τ hφ0) :=
    congrArg (fun x => x.face (𝟙 L) (Face.holds_comp τ hφ0)) ha
  refine (heq_of_eq ha_face).trans ?_
  dsimp only [Tube.at0]
  have hface_eq : (τ ≫ σ) ≫ CubeCat.face0 J = (τ ≫ CubeCat.face0 K) ≫ cubeLift σ := by
    rw [Category.assoc, Category.assoc, ← face0_cubeLift]
  have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
      ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
        (hφ₁ : φ.holds (ρ₁ ≫ g)) (hφ₂ : φ.holds (ρ₂ ≫ g)),
      HEq ((u.val ρ₁ h₁).face (𝟙 L) hφ₁) ((u.val ρ₂ h₂).face (𝟙 L) hφ₂) := by
    rintro _ _ rfl _ _ _ _; rfl
  exact h2 _ _ hface_eq _ _ _ _

/-- Step 2: the `T`-filler on `K × 1` when `φ` holds on `cubeLift σ ≫ g`. -/
private def step2TFill {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    D.tfiber (cubeLift σ ≫ g) hφ_lift :=
  (D.tcomp (cubeLift σ ≫ g) hφ_lift).fill
    (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ)
    (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
    (step2TAgree D g ψ u a₀ hagree σ hφ_lift)

/-- Step 2: the top element `t₁' : T(σ ≫ face1 J ≫ g)` from `step2TFill`. -/
private def step2T1 {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    D.tfiber (σ ≫ CubeCat.face1 J ≫ g) (by
      have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
        rw [← Category.assoc, face1_cubeLift, Category.assoc]
      rw [← h1]; exact Face.holds_comp (CubeCat.face1 K) hφ_lift) :=
  have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  D.tcast h1 (D.trestr (CubeCat.face1 K) (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift))

/-- Step 2: the comparison path `ω` in `B` from `e(t₁')` (at `j = 0`) to `a₁'` (at `j = 1`),
    constructed by a single Kan composition in `B` along `i : 0 → 1` over `(K × 1) × 1`. -/
private def step2Omega {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    B.fam.fiber (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g) :=
  -- Coordinates on `(K × 1_j) × 1_i`:
  -- `g_box : (K × 1_j) × 1_i ⟶ I` sends `(k, j, i) ↦ g(σ(k), i)`
  -- i.e. `g_box := cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g`!
  let g_box : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I :=
    cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g
  let hagree_B : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      B.fam.restr τ (CubeCat.face0 J ≫ g) a₀.base = (unglueTube D g ψ u).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree τ hτ)
  let b_fill : B.fam.fiber g := B.comp.fill g ψ (unglueTube D g ψ u) a₀.base hagree_B
  let t_fill := step2TFill D g ψ u a₀ hagree σ hφ_lift
  -- Face on `K × 1_j`: `(j = 0) ∨ (j = 1) ∨ wk_K*(σ*ψ)`
  let faceJ0 : Face (CubeCat.prod K CubeCat.one).dim := Face.eq0 (CubeCat.snd K CubeCat.one 0)
  let faceJ1 : Face (CubeCat.prod K CubeCat.one).dim := Face.eq1 (CubeCat.snd K CubeCat.one 0)
  let facePsi : Face (CubeCat.prod K CubeCat.one).dim := Face.subst (CubeCat.wk K) (Face.subst σ ψ)
  -- Side on `j = 0`: `e(t_fill)` (independent of `j`)
  let sideJ0 : PartialElem B.fam g_box (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) faceJ0) :=
    PartialElem.ofTotal B.fam g_box _
      (B.fam.restr (cubeLift (CubeCat.wk K)) (cubeLift σ ≫ g) (D.emap (cubeLift σ ≫ g) hφ_lift t_fill))
  -- Side on `j = 1`: `b_fill` restricted along `cubeLift σ` (independent of `j`)
  let sideJ1 : PartialElem B.fam g_box (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) faceJ1) :=
    PartialElem.ofTotal B.fam g_box _
      (B.fam.restr (cubeLift (CubeCat.wk K) ≫ cubeLift σ) g b_fill)
  -- Disjointness of `j = 0` and `j = 1`:
  let sideJ01 : PartialElem B.fam g_box
      (Face.or (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) faceJ0)
               (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) faceJ1)) :=
    PartialElem.union sideJ0 sideJ1 fun {L} τ h0 h1 => by
      exfalso
      have h0' := (Face.holds_subst_iff faceJ0 (CubeCat.wk _) τ).mp h0
      have h1' := (Face.holds_subst_iff faceJ1 (CubeCat.wk _) τ).mp h1
      rw [Face.holds, Face.eq_top_iff_mid] at h0' h1'
      dsimp only [faceJ0, faceJ1, Face.subst, Face.eq0, Face.eq1] at h0' h1'
      simp only [decide_eq_true_eq] at h0' h1'
      rw [h0'] at h1'; cases h1'
  -- Side on `facePsi`: `u.base` pulled back along `cubeLift (wk K) ≫ cubeLift σ`
  let sidePsi : PartialElem B.fam g_box (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) facePsi) :=
    { val := fun {L} τ hτ =>
        have hτ' : (Face.subst (CubeCat.wk J) ψ).holds (τ ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ) := by
          have heq : Face.subst (cubeLift (CubeCat.wk K) ≫ cubeLift σ) (Face.subst (CubeCat.wk J) ψ) =
              Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) facePsi := by
            dsimp only [facePsi]
            rw [face_subst_comp, face_subst_comp, face_subst_comp]
            have hwk : (cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ CubeCat.wk J =
                (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K) ≫ σ := by
              rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc]
            exact congrArg (fun (t : _ ⟶ J) => Face.subst t ψ) hwk
          exact (Face.holds_subst_iff (Face.subst (CubeCat.wk J) ψ) _ τ).mp (by rw [heq]; exact hτ)
        (u.val (τ ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ) hτ').base
      nat := fun h τ hτ => congrArg GlueElem.base (u.nat h (τ ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ) _) }
  -- Full tube on `(j = 0 ∨ j = 1) ∨ facePsi`:
  have hcompat01_psi : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
      (h01 : (Face.or (Face.subst (CubeCat.wk _) faceJ0) (Face.subst (CubeCat.wk _) faceJ1)).holds τ)
      (hψ : (Face.subst (CubeCat.wk _) facePsi).holds τ),
      sideJ01.val τ h01 = sidePsi.val τ hψ := fun {L} τ h01 hψ => by
    rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
    · rw [PartialElem.union_left _ _ _ τ h0]
      dsimp only [sideJ0, sidePsi, PartialElem.ofTotal]
      rw [← B.fam.restr_comp, D.emap_restr]
      have hτ_t : (Face.subst (CubeCat.wk K) (Face.subst σ ψ)).holds (τ ≫ cubeLift (CubeCat.wk K)) := by
        have heq : Face.subst (cubeLift (CubeCat.wk K)) (Face.subst (CubeCat.wk K) (Face.subst σ ψ)) =
            Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) facePsi := by
          dsimp only [facePsi]
          rw [face_subst_comp (cubeLift (CubeCat.wk K)), face_subst_comp (CubeCat.wk (CubeCat.prod K CubeCat.one))]
          exact congrArg (fun (t : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ K) =>
            Face.subst t (Face.subst σ ψ)) (cubeLift_wk (CubeCat.wk K))
        exact (Face.holds_subst_iff _ _ τ).mp (by rw [heq]; exact hψ)
      have hft := (D.tcomp (cubeLift σ ≫ g) hφ_lift).fill_tube
        (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ)
        (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
        (step2TAgree D g ψ u a₀ hagree σ hφ_lift) (τ ≫ cubeLift (CubeCat.wk K)) hτ_t
      dsimp only [GlueData.toHSFam, t_fill, step2TFill] at hft ⊢
      exact (congrArg (D.emap _ _) hft).trans
        (((u.val ((τ ≫ cubeLift (CubeCat.wk K)) ≫ cubeLift σ) _).coh (𝟙 L) _).trans
          (B.fam.restr_id _ _))
    · rw [PartialElem.union_right _ _ _ τ h1]
      dsimp only [sideJ1, sidePsi, PartialElem.ofTotal]
      change B.fam.restr τ ((cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ g) _ = _
      rw [← B.fam.restr_comp]
      have hτ_b : (Face.subst (CubeCat.wk J) ψ).holds (τ ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ) := by
        have heq : Face.subst (cubeLift (CubeCat.wk K) ≫ cubeLift σ) (Face.subst (CubeCat.wk J) ψ) =
            Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) facePsi := by
          dsimp only [facePsi]
          rw [face_subst_comp, face_subst_comp, face_subst_comp]
          have hwk : (cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ CubeCat.wk J =
              (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K) ≫ σ := by
            rw [Category.assoc, cubeLift_wk, ← Category.assoc, cubeLift_wk, Category.assoc]
          exact congrArg (fun (t : _ ⟶ J) => Face.subst t ψ) hwk
        exact (Face.holds_subst_iff _ _ τ).mp (by rw [heq]; exact hψ)
      exact B.comp.fill_tube g ψ (unglueTube D g ψ u) a₀.base hagree_B
        (τ ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ) hτ_b
  let tube : Tube B.fam g_box (Face.or (Face.or faceJ0 faceJ1) facePsi) :=
    { val := fun τ hτ => (PartialElem.union sideJ01 sidePsi hcompat01_psi).val τ hτ
      nat := fun h τ hτ => (PartialElem.union sideJ01 sidePsi hcompat01_psi).nat h τ hτ }
  -- Base at `i = 0`: constant in `j`, equal to `a₀.base` restricted along `wk K ≫ σ`!
  have hg0 : CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g_box =
      (CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g := by
    dsimp only [g_box]
    rw [← Category.assoc, face0_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face0 K),
      face0_cubeLift, Category.assoc, Category.assoc]
  let base : B.fam.fiber (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g_box) :=
    cast (congrArg B.fam.fiber hg0.symm) (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g) a₀.base)
  have hagree_box : ∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod K CubeCat.one)
      (hτ : (Face.or (Face.or faceJ0 faceJ1) facePsi).holds τ),
      B.fam.restr τ (CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ g_box) base =
        tube.at0.val τ hτ := fun {L} τ hτ => by
    dsimp only [base, tube, Tube.at0]
    refine eq_of_heq ?_
    have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I)
        (hg' : (CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g = g'),
        HEq (B.fam.restr τ g' (cast (congrArg B.fam.fiber hg')
            (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g) a₀.base)))
          (B.fam.restr τ ((CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g)
            (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g) a₀.base)) := by
      rintro _ rfl; rfl
    refine (hcast _ hg0.symm).trans ?_
    rw [← B.fam.restr_comp]
    rcases (Face.holds_or_iff _ _ τ).mp hτ with h01 | hψ
    · have h01' : (Face.or (Face.subst (CubeCat.wk _) faceJ0) (Face.subst (CubeCat.wk _) faceJ1)).holds
          (τ ≫ CubeCat.face0 (CubeCat.prod K CubeCat.one)) := by
        have h1 : Face.subst (CubeCat.face0 (CubeCat.prod K CubeCat.one))
            (Face.or (Face.subst (CubeCat.wk _) faceJ0) (Face.subst (CubeCat.wk _) faceJ1)) =
            Face.or faceJ0 faceJ1 := by
          change Face.or (Face.subst _ (Face.subst _ faceJ0)) (Face.subst _ (Face.subst _ faceJ1)) = _
          rw [face_subst_comp, face_subst_comp, CubeCat.face0_wk, face_subst_id, face_subst_id]
        exact (Face.holds_subst_iff _ _ τ).mp (by rw [h1]; exact h01)
      rw [PartialElem.union_left _ _ _ _ h01']
      rcases (Face.holds_or_iff faceJ0 faceJ1 τ).mp h01 with h0 | h1
      · have h0' : (Face.subst (CubeCat.wk _) faceJ0).holds (τ ≫ CubeCat.face0 _) := by
          have hs : Face.subst (CubeCat.face0 _) (Face.subst (CubeCat.wk _) faceJ0) = faceJ0 := by
            rw [face_subst_comp, CubeCat.face0_wk, face_subst_id]
          exact (Face.holds_subst_iff _ _ τ).mp (by rw [hs]; exact h0)
        rw [PartialElem.union_left _ _ _ _ h0']
        dsimp only [sideJ0, PartialElem.ofTotal]
        rw [← B.fam.restr_comp, D.emap_restr]
        have hcomm : (τ ≫ CubeCat.face0 (CubeCat.prod K CubeCat.one)) ≫ cubeLift (CubeCat.wk K) =
            (τ ≫ CubeCat.wk K) ≫ CubeCat.face0 K := by
          rw [Category.assoc, face0_cubeLift, ← Category.assoc]
        have hf0 := (D.tcomp (cubeLift σ ≫ g) hφ_lift).fill_face0
          (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ)
          (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
          (step2TAgree D g ψ u a₀ hagree σ hφ_lift)
        dsimp only [GlueData.toHSFam, t_fill, step2TFill] at hf0 ⊢
        have hr1 : HEq (D.trestr ((τ ≫ CubeCat.face0 _) ≫ cubeLift (CubeCat.wk K)) (cubeLift σ ≫ g) hφ_lift
              (step2TFill D g ψ u a₀ hagree σ hφ_lift))
            (D.trestr (τ ≫ CubeCat.wk K) (CubeCat.face0 K ≫ cubeLift σ ≫ g) (Face.holds_comp _ hφ_lift)
              (step2TBase D g a₀ σ hφ_lift)) := by
          have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod K CubeCat.one), ρ₁ = ρ₂ →
              HEq (D.trestr ρ₁ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift))
                (D.trestr ρ₂ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift)) := by
            rintro _ _ rfl; rfl
          refine (h2 _ _ hcomm).trans ?_
          rw [D.trestr_comp]
          exact heq_of_eq (congrArg (D.trestr (τ ≫ CubeCat.wk K) (CubeCat.face0 K ≫ cubeLift σ ≫ g) _) hf0)
        have he1 : ∀ (g₁ g₂ : L ⟶ I), g₁ = g₂ → ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
            (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
            HEq (D.emap g₁ h₁ x₁) (D.emap g₂ h₂ x₂) := by
          rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
        refine (?_ : HEq _ _).trans (he1 _ _ (by rw [← Category.assoc, hcomm, Category.assoc, Category.assoc]) _ _ _ _ hr1).symm
        dsimp only [step2TBase]
        have h0eq : CubeCat.face0 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face0 J ≫ g := by
          rw [← Category.assoc, face0_cubeLift, Category.assoc]
        have hcast2 : ∀ (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
            (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
            HEq (D.emap _ _ (D.trestr (τ ≫ CubeCat.wk K) g₁ h₁ x₁))
              (D.emap _ _ (D.trestr (τ ≫ CubeCat.wk K) g₂ h₂ x₂)) := by
          rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
        refine (?_ : HEq _ _).trans (hcast2 _ _ h0eq _ _ _ _ (D.tcast_heq h0eq.symm _)).symm
        rw [← D.emap_restr, a₀.coh, ← B.fam.restr_comp]
        exact HEq.rfl
      · have h1' : (Face.subst (CubeCat.wk _) faceJ1).holds (τ ≫ CubeCat.face0 _) := by
          have hs : Face.subst (CubeCat.face0 _) (Face.subst (CubeCat.wk _) faceJ1) = faceJ1 := by
            rw [face_subst_comp, CubeCat.face0_wk, face_subst_id]
          exact (Face.holds_subst_iff _ _ τ).mp (by rw [hs]; exact h1)
        rw [PartialElem.union_right _ _ _ _ h1']
        dsimp only [sideJ1, PartialElem.ofTotal]
        change _ ≍ B.fam.restr _ ((cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ g) _
        rw [← B.fam.restr_comp]
        have hcomm : (τ ≫ CubeCat.face0 (CubeCat.prod K CubeCat.one)) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ =
            (τ ≫ CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J := by
          rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 (CubeCat.prod K CubeCat.one)),
            face0_cubeLift, Category.assoc, face0_cubeLift]; rfl
        refine (?_ : HEq _ _).trans (B.fam.restr_heq_of_eq hcomm.symm g b_fill)
        rw [B.fam.restr_comp (τ ≫ CubeCat.wk K ≫ σ) (CubeCat.face0 J) g b_fill]
        exact heq_of_eq (congrArg (B.fam.restr (τ ≫ CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g))
          (B.comp.fill_face0 g ψ (unglueTube D g ψ u) a₀.base hagree_B)).symm
    · have hψ' : (Face.subst (CubeCat.wk _) facePsi).holds (τ ≫ CubeCat.face0 _) := by
        have hs : Face.subst (CubeCat.face0 _) (Face.subst (CubeCat.wk _) facePsi) = facePsi := by
          rw [face_subst_comp, CubeCat.face0_wk, face_subst_id]
        exact (Face.holds_subst_iff _ _ τ).mp (by rw [hs]; exact hψ)
      rw [PartialElem.union_right _ _ _ _ hψ']
      dsimp only [sidePsi]
      have hτ_ψ : ψ.holds (τ ≫ CubeCat.wk K ≫ σ) := by
        dsimp only [facePsi] at hψ
        rw [face_subst_comp] at hψ
        exact (Face.holds_subst_iff ψ (CubeCat.wk K ≫ σ) τ).mp hψ
      have ha := hagree_B (τ ≫ CubeCat.wk K ≫ σ) hτ_ψ
      refine (heq_of_eq ha).trans ?_
      dsimp only [Tube.at0, unglueTube]
      have hcomm : (τ ≫ CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J =
          (τ ≫ CubeCat.face0 (CubeCat.prod K CubeCat.one)) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ :=
        Eq.symm (by
          rw [Category.assoc, ← Category.assoc (f := CubeCat.face0 (CubeCat.prod K CubeCat.one)),
            face0_cubeLift, Category.assoc, face0_cubeLift]; rfl)
      have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
          HEq (u.val ρ₁ h₁).base (u.val ρ₂ h₂).base := by rintro _ _ rfl _ _; rfl
      exact h2 _ _ hcomm _ _
  have hg1 : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ g_box =
      CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
    dsimp only [g_box]
    rw [← Category.assoc, face1_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face1 K),
      face1_cubeLift, Category.assoc]
  cast (congrArg B.fam.fiber hg1)
    (B.comp.comp g_box (Face.or (Face.or faceJ0 faceJ1) facePsi) tube base hagree_box)

/-- Step 2 endpoints and face agreement for `step2Omega`:
    - at `j = 0`: `e(t₁')`
    - at `j = 1`: `a₁'`
    - on `σ*ψ`: constant at `u₁.base` -/
private theorem step2Omega_face0 {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    HEq (B.fam.restr (CubeCat.face0 K) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
          (step2Omega D g ψ u a₀ hagree σ hφ_lift))
        (D.emap (σ ≫ CubeCat.face1 J ≫ g) (by
            have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
              rw [← Category.assoc, face1_cubeLift, Category.assoc]
            rw [← h1]; exact Face.holds_comp (CubeCat.face1 K) hφ_lift)
          (step2T1 D g ψ u a₀ hagree σ hφ_lift)) := by
  dsimp only [step2Omega]
  have hg1 : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g =
      CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face1 K),
      face1_cubeLift]; rfl
  have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g)),
      HEq (B.fam.restr (CubeCat.face0 K) g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr (CubeCat.face0 K) (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g) x) := by
    rintro _ rfl _; rfl
  refine (hcast _ hg1 _).trans ?_
  have hj0 : (Face.or (Face.or (Face.eq0 (CubeCat.snd K CubeCat.one 0)) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))
      (Face.subst (CubeCat.wk K) (Face.subst σ ψ))).holds (CubeCat.face0 K) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inl (holds_face0_eq0 K))))
  rw [B.comp.comp_face _ _ _ _ _ (CubeCat.face0 K) hj0]
  dsimp only [Tube.at1]
  have h0' : (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0))).holds
      (CubeCat.face0 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) := by
    rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id]
    exact holds_face0_eq0 K
  have h01' : (Face.or (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0)))
      (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))).holds
      (CubeCat.face0 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl h0')
  dsimp only [PartialElem.union]
  simp only [(Face.eq_top_iff_mid _).mp h01', (Face.eq_top_iff_mid _).mp h0', ↓reduceDIte]
  dsimp only [PartialElem.ofTotal]
  rw [← B.fam.restr_comp, D.emap_restr]
  have hcomm : (CubeCat.face0 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) ≫ cubeLift (CubeCat.wk K) =
      CubeCat.face1 K := by
    rw [Category.assoc, face1_cubeLift, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]
  dsimp only [step2T1]
  have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  have heq : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
      (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
      HEq (D.emap g₁ h₁ x₁) (D.emap g₂ h₂ x₂) := by
    rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
  refine heq _ _ (by rw [← Category.assoc, hcomm, Category.assoc, h1]) _ _ _ _ ?_
  have htr : ∀ (ρ₁ ρ₂ : K ⟶ CubeCat.prod K CubeCat.one), ρ₁ = ρ₂ →
      HEq (D.trestr ρ₁ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift))
        (D.trestr ρ₂ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift)) := by
    rintro _ _ rfl; rfl
  exact (htr _ _ hcomm).trans (D.tcast_heq h1 _).symm

private theorem step2Omega_face1 {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    HEq (B.fam.restr (CubeCat.face1 K) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
          (step2Omega D g ψ u a₀ hagree σ hφ_lift))
        (B.fam.restr σ (CubeCat.face1 J ≫ g)
          (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
            (fun τ hτ => congrArg GlueElem.base (hagree τ hτ)))) := by
  dsimp only [step2Omega]
  have hg1 : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g =
      CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face1 K),
      face1_cubeLift, Category.assoc]
  have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g)),
      HEq (B.fam.restr (CubeCat.face1 K) g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr (CubeCat.face1 K) (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g) x) := by
    rintro _ rfl _; rfl
  refine (hcast _ hg1 _).trans ?_
  have hj1 : (Face.or (Face.or (Face.eq0 (CubeCat.snd K CubeCat.one 0)) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))
      (Face.subst (CubeCat.wk K) (Face.subst σ ψ))).holds (CubeCat.face1 K) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl ((Face.holds_or_iff _ _ _).mpr (Or.inr (holds_face1_eq1 K))))
  rw [B.comp.comp_face _ _ _ _ _ (CubeCat.face1 K) hj1]
  dsimp only [Tube.at1]
  have h1' : (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd K CubeCat.one 0))).holds
      (CubeCat.face1 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) := by
    rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id]
    exact holds_face1_eq1 K
  have h01' : (Face.or (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0)))
      (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))).holds
      (CubeCat.face1 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inr h1')
  have h0_false : ¬ (Face.subst (CubeCat.face1 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one))
      (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0)))).1 (fun _ => .mid) = true := by
    intro h
    have h' : (Face.eq0 (CubeCat.snd K CubeCat.one 0)).holds (CubeCat.face1 K) := by
      rw [Face.holds, Face.eq_top_iff_mid]
      rw [face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id] at h
      exact h
    exact not_holds_face1_eq0 K h'
  dsimp only [PartialElem.union]
  simp only [(Face.eq_top_iff_mid _).mp h01', h0_false, ↓reduceDIte]
  dsimp only [PartialElem.ofTotal]
  change B.fam.restr _ ((cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ g) _ ≍ _
  rw [← B.fam.restr_comp]
  have hcomm : (CubeCat.face1 K ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) ≫
      cubeLift (CubeCat.wk K) ≫ cubeLift σ = σ ≫ CubeCat.face1 J := by
    rw [Category.assoc, ← Category.assoc (f := CubeCat.face1 (CubeCat.prod K CubeCat.one)),
      face1_cubeLift, ← Category.assoc, ← Category.assoc, CubeCat.face1_wk, Category.id_comp, face1_cubeLift]
  refine (B.fam.restr_heq_of_eq hcomm g _).trans ?_
  rw [B.fam.restr_comp]
  exact heq_of_eq (congrArg (B.fam.restr σ (CubeCat.face1 J ≫ g)) (B.comp.fill_face1 _ _ _ _ _))

/-- Step 2 packaged as a `FiberElem` over `a₁'|_σ` for any `σ : K ⟶ J` with `δ.holds σ`. -/
private def step2Fiber {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hδ : (Face.forallOne (Face.subst g φ)).holds σ) :
    FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) (holds_face1_of_forallOne g hδ))
      (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
      (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) (holds_face1_of_forallOne g hδ))
      (𝟙 K)
      (B.fam.restr σ (CubeCat.face1 J ≫ g)
        (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
          (fun τ hτ => congrArg GlueElem.base (hagree τ hτ)))) where
  val := step2T1 D g ψ u a₀ hagree σ (holds_lift_of_forallOne g hδ)
  path := step2Omega D g ψ u a₀ hagree σ (holds_lift_of_forallOne g hδ)
  path0 := step2Omega_face0 D g ψ u a₀ hagree σ (holds_lift_of_forallOne g hδ)
  path1 := step2Omega_face1 D g ψ u a₀ hagree σ (holds_lift_of_forallOne g hδ)

/-- On `ψ`, `step2T1` agrees with `u.at1`'s face component! -/
private theorem step2T1_psi {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) (hψ : ψ.holds σ) :
    step2T1 D g ψ u a₀ hagree σ hφ_lift =
      (u.at1.val σ hψ).face (𝟙 K) (by
        have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
          rw [← Category.assoc, face1_cubeLift, Category.assoc]
        rw [← h1]; exact Face.holds_comp (CubeCat.face1 K) hφ_lift) := by
  dsimp only [step2T1, step2TFill]
  refine eq_of_heq ((D.tcast_heq _ _).trans ?_)
  have h1 := (D.tcomp (cubeLift σ ≫ g) hφ_lift).fill_face1
    (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ)
    (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
    (step2TAgree D g ψ u a₀ hagree σ hφ_lift)
  have hψ1 : (Face.subst σ ψ).holds (𝟙 K) := (Face.holds_subst_iff ψ σ (𝟙 K)).mpr (by rw [Category.id_comp]; exact hψ)
  have hf := (D.tcomp (cubeLift σ ≫ g) hφ_lift).comp_face
    (𝟙 (CubeCat.prod K CubeCat.one)) (Face.subst σ ψ)
    (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
    (step2TAgree D g ψ u a₀ hagree σ hφ_lift) (𝟙 K) hψ1
  dsimp only [GlueData.toHSFam] at h1 hf
  rw [D.trestr_id] at hf
  refine (heq_of_eq (h1.trans hf)).trans ?_
  dsimp only [Tube.at1, step2TTube]
  have hcomm : (𝟙 K ≫ CubeCat.face1 K) ≫ cubeLift σ = σ ≫ CubeCat.face1 J := by
    rw [Category.id_comp, face1_cubeLift]
  have h2 : ∀ (ρ₁ ρ₂ : K ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
      ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
        (hφ₁ : φ.holds (ρ₁ ≫ g)) (hφ₂ : φ.holds (ρ₂ ≫ g)),
      HEq ((u.val ρ₁ h₁).face (𝟙 K) hφ₁) ((u.val ρ₂ h₂).face (𝟙 K) hφ₂) := by
    rintro _ _ rfl _ _ _ _; rfl
  exact h2 _ _ hcomm _ _ _ _

/-- On `ψ`, `step2Omega` is the constant path `refl (u.at1.val σ hψ).base`! -/
private theorem step2Omega_psi {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) (hψ : ψ.holds σ) :
    step2Omega D g ψ u a₀ hagree σ hφ_lift =
      B.fam.restr (CubeCat.wk K) (σ ≫ CubeCat.face1 J ≫ g) (u.at1.val σ hψ).base := by
  dsimp only [step2Omega]
  have hg1 : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g =
      CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face1 K),
      face1_cubeLift]; rfl
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  have hψ_wk : (Face.or (Face.or (Face.eq0 (CubeCat.snd K CubeCat.one 0)) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))
      (Face.subst (CubeCat.wk K) (Face.subst σ ψ))).holds (𝟙 (CubeCat.prod K CubeCat.one)) := by
    apply (Face.holds_or_iff _ _ _).mpr; right
    rw [face_subst_comp]
    exact (Face.holds_subst_iff ψ (CubeCat.wk K ≫ σ) (𝟙 _)).mpr
      (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.wk K) hψ)
  rw [← B.fam.restr_id _ (B.comp.comp _ _ _ _ _)]
  rw [B.comp.comp_face _ _ _ _ _ (𝟙 (CubeCat.prod K CubeCat.one)) hψ_wk]
  dsimp only [Tube.at1]
  have hψ' : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one))
      (Face.subst (CubeCat.wk K) (Face.subst σ ψ))).holds
      (𝟙 (CubeCat.prod K CubeCat.one) ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) := by
    rw [Category.id_comp, Face.holds, face_subst_comp, CubeCat.face1_wk, face_subst_id]
    exact (Face.holds_subst_iff ψ (CubeCat.wk K ≫ σ) (𝟙 _)).mpr
      (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.wk K) hψ)
  rw [PartialElem.union_right _ _ _ _ hψ']
  have hcomm : (𝟙 (CubeCat.prod K CubeCat.one) ≫ CubeCat.face1 (CubeCat.prod K CubeCat.one)) ≫
      cubeLift (CubeCat.wk K) ≫ cubeLift σ = CubeCat.wk K ≫ σ ≫ CubeCat.face1 J := by
    rw [Category.id_comp, ← Category.assoc, face1_cubeLift, Category.assoc, face1_cubeLift]
  have hun := congrArg GlueElem.base (u.nat (CubeCat.wk K) (σ ≫ CubeCat.face1 J) (by
    rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hψ))
  refine (?_ : HEq _ _).trans (heq_of_eq hun).symm
  have h2 : ∀ (ρ₁ ρ₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
      ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
        (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
      HEq (u.val ρ₁ h₁).base (u.val ρ₂ h₂).base := by rintro _ _ rfl _ _; rfl
  exact h2 _ _ hcomm _ _

private theorem compStruct_fill_pull {I K J : CubeCat} {A : HSFam.{u} I} (C : CompStruct A)
    (f : K ⟶ I) (g : CubeCat.prod J CubeCat.one ⟶ K) (φ : Face J.dim)
    (u : Tube A (g ≫ f) φ) (a₀ : A.fiber (CubeCat.face0 J ≫ g ≫ f))
    (hagree : ∀ {L : CubeCat} (σ : L ⟶ J) (hσ : φ.holds σ),
      A.restr σ (CubeCat.face0 J ≫ g ≫ f) a₀ = u.at0.val σ hσ) :
    C.fill (g ≫ f) φ u a₀ hagree =
      (C.pull f).fill g φ ⟨u.val, u.nat⟩ a₀ hagree := rfl

/-- Naturality of `step2TFill` under precomposition `h : L ⟶ K`. -/
private theorem step2TFill_natural {L K J : CubeCat} (h : L ⟶ K)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    HEq (D.trestr (cubeLift h) (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift))
        (step2TFill D g ψ u a₀ hagree (h ≫ σ) (by
          have hl : cubeLift (h ≫ σ) ≫ g = cubeLift h ≫ cubeLift σ ≫ g := by
            rw [← Category.assoc, cubeLift_comp]
          rw [hl]; exact Face.holds_comp (cubeLift h) hφ_lift)) := by
  dsimp only [step2TFill]
  have hfn := (D.tcomp (cubeLift σ ≫ g) hφ_lift).fill_natural h (𝟙 (CubeCat.prod K CubeCat.one))
    (Face.subst σ ψ) (step2TTube D g ψ u σ hφ_lift) (step2TBase D g a₀ σ hφ_lift)
    (step2TAgree D g ψ u a₀ hagree σ hφ_lift)
  dsimp only [GlueData.toHSFam] at hfn ⊢
  refine (heq_of_eq hfn).trans ?_
  have hcomp_nat := D.tcomp_natural (cubeLift h) (cubeLift σ ≫ g) hφ_lift
  have hhl : cubeLift h ≫ cubeLift σ ≫ g = cubeLift (h ≫ σ) ≫ g := by
    rw [← Category.assoc, cubeLift_comp]
  have hcong : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
      ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
        (C₁ : CompStruct (D.toHSFam g₁ h₁)) (C₂ : CompStruct (D.toHSFam g₂ h₂)), HEq C₁ C₂ →
      ∀ (f₁ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod L CubeCat.one)
        (f₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.prod L CubeCat.one), f₁ = f₂ →
      ∀ (ψ₁ ψ₂ : Face L.dim), ψ₁ = ψ₂ →
      ∀ (u₁ : Tube (D.toHSFam g₁ h₁) f₁ ψ₁) (u₂ : Tube (D.toHSFam g₂ h₂) f₂ ψ₂), HEq u₁ u₂ →
      ∀ (b₁ : (D.toHSFam g₁ h₁).fiber (CubeCat.face0 L ≫ f₁))
        (b₂ : (D.toHSFam g₂ h₂).fiber (CubeCat.face0 L ≫ f₂)), HEq b₁ b₂ →
      ∀ ha₁ ha₂, HEq (C₁.fill f₁ ψ₁ u₁ b₁ ha₁) (C₂.fill f₂ ψ₂ u₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ _ _ hC _ _ rfl _ _ rfl _ _ hu _ _ hb _ _
    cases eq_of_heq hC; cases eq_of_heq hu; cases eq_of_heq hb; rfl
  have hcomp_nat2 : HEq ((D.tcomp (cubeLift σ ≫ g) hφ_lift).pull (cubeLift h))
      (D.tcomp (cubeLift (h ≫ σ) ≫ g) (by rw [← hhl]; exact Face.holds_comp (cubeLift h) hφ_lift)) := by
    rw [hcomp_nat]
    have htc : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
        ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂), HEq (D.tcomp g₁ h₁) (D.tcomp g₂ h₂) := by
      rintro _ _ rfl _ _; rfl
    exact htc _ _ hhl _ _
  refine (heq_of_eq (compStruct_fill_pull (D.tcomp (cubeLift σ ≫ g) hφ_lift) (cubeLift h)
    (𝟙 (CubeCat.prod L CubeCat.one)) _ _ _ _)).trans ?_
  refine hcong _ _ hhl (Face.holds_comp (cubeLift h) hφ_lift) _
    ((D.tcomp (cubeLift σ ≫ g) hφ_lift).pull (cubeLift h)) _
    hcomp_nat2 (𝟙 _) (𝟙 _) rfl _ _ (face_subst_comp h σ ψ) _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
        ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (ψ₁ ψ₂ : Face L.dim), ψ₁ = ψ₂ →
        ∀ (t₁ : Tube (D.toHSFam g₁ h₁) (𝟙 _) ψ₁) (t₂ : Tube (D.toHSFam g₂ h₂) (𝟙 _) ψ₂),
        (∀ {M} (τ : M ⟶ CubeCat.prod L CubeCat.one) (hτ₁ : (Face.subst (CubeCat.wk L) ψ₁).holds τ)
          (hτ₂ : (Face.subst (CubeCat.wk L) ψ₂).holds τ), HEq (t₁.val τ hτ₁) (t₂.val τ hτ₂)) →
        HEq t₁ t₂ := by
      rintro _ _ rfl _ _ _ _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun τ hτ => eq_of_heq (hv τ hτ hτ))
    refine htube _ _ hhl _ _ _ _ (face_subst_comp h σ ψ) _ _ fun {M} τ hτ₁ hτ₂ => ?_
    dsimp only [Tube.pull, step2TTube]
    have hcomm : (τ ≫ cubeLift h) ≫ cubeLift σ = τ ≫ cubeLift (h ≫ σ) := by
      rw [Category.assoc, cubeLift_comp]
    have h2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
          (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
          (hφ₁ : φ.holds (ρ₁ ≫ g)) (hφ₂ : φ.holds (ρ₂ ≫ g)),
        HEq ((u.val ρ₁ h₁).face (𝟙 M) hφ₁) ((u.val ρ₂ h₂).face (𝟙 M) hφ₂) := by
      rintro _ _ rfl _ _ _ _; rfl
    exact h2 _ _ hcomm _ _ _ _
  · refine (cast_heq _ _).trans ?_
    dsimp only [step2TBase]
    have h0 : CubeCat.face0 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face0 J ≫ g := by
      rw [← Category.assoc, face0_cubeLift, Category.assoc]
    have hcast : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
        (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
        HEq (D.trestr h g₁ h₁ x₁) (D.trestr h g₂ h₂ x₂) := by
      rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
    refine (hcast _ _ h0 _ _ _ _ (D.tcast_heq h0.symm _)).trans ?_
    rw [a₀.face_nat h σ _]
    exact (D.tcast_heq _ _).symm

/-- Naturality of `step2T1` under precomposition `h : L ⟶ K`. -/
private theorem step2T1_natural {L K J : CubeCat} (h : L ⟶ K)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    D.trestr h (σ ≫ CubeCat.face1 J ≫ g) _ (step2T1 D g ψ u a₀ hagree σ hφ_lift) =
      step2T1 D g ψ u a₀ hagree (h ≫ σ) (by
        have hl : cubeLift (h ≫ σ) ≫ g = cubeLift h ≫ cubeLift σ ≫ g := by
          rw [← Category.assoc, cubeLift_comp]
        rw [hl]; exact Face.holds_comp (cubeLift h) hφ_lift) := by
  dsimp only [step2T1]
  refine eq_of_heq ((?_ : HEq _ _).trans (D.tcast_heq _ _).symm)
  have h1 : CubeCat.face1 K ≫ cubeLift σ ≫ g = σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  have hcast : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
      (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂), HEq x₁ x₂ →
      HEq (D.trestr h g₁ h₁ x₁) (D.trestr h g₂ h₂ x₂) := by
    rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
  refine (hcast _ _ h1.symm _ _ _ _ (D.tcast_heq h1 _)).trans ?_
  rw [← D.trestr_comp]
  have hcomm : h ≫ CubeCat.face1 K = CubeCat.face1 L ≫ cubeLift h := (face1_cubeLift h).symm
  have htr : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod K CubeCat.one), ρ₁ = ρ₂ →
      HEq (D.trestr ρ₁ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift))
        (D.trestr ρ₂ (cubeLift σ ≫ g) hφ_lift (step2TFill D g ψ u a₀ hagree σ hφ_lift)) := by
    rintro _ _ rfl; rfl
  refine (htr _ _ hcomm).trans ?_
  rw [D.trestr_comp]
  have hcast2 : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
      ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂),
      HEq x₁ x₂ →
      HEq (D.trestr (CubeCat.face1 L) g₁ h₁ x₁) (D.trestr (CubeCat.face1 L) g₂ h₂ x₂) := by
    rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
  exact hcast2 _ _ (by rw [← Category.assoc, cubeLift_comp]) _ _ _ _
    (step2TFill_natural D h g ψ u a₀ hagree σ hφ_lift)

/-- Naturality of `step2Omega` under precomposition `h : L ⟶ K`. -/
private theorem step2Omega_natural {L K J : CubeCat} (h : L ⟶ K)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ_lift : φ.holds (cubeLift σ ≫ g)) :
    B.fam.restr (cubeLift h) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
      (step2Omega D g ψ u a₀ hagree σ hφ_lift) =
      cast (congrArg B.fam.fiber (by rw [← Category.assoc (f := cubeLift h), cubeLift_wk]; rfl))
        (step2Omega D g ψ u a₀ hagree (h ≫ σ) (by
          have hl : cubeLift (h ≫ σ) ≫ g = cubeLift h ≫ cubeLift σ ≫ g := by
            rw [← Category.assoc, cubeLift_comp]
          rw [hl]; exact Face.holds_comp (cubeLift h) hφ_lift)) := by
  dsimp only [step2Omega]
  refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hg1K : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g =
      CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face1 K),
      face1_cubeLift]; rfl
  have hcast : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I)
      (hg' : CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g)),
      HEq (B.fam.restr (cubeLift h) g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr (cubeLift h) (CubeCat.face1 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g) x) := by
    rintro _ rfl _; rfl
  refine (hcast _ hg1K _).trans ?_
  refine (B.comp.comp_natural (cubeLift h) _ _ _ _ _).trans ?_
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have hbox : cubeLift (cubeLift h) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g =
      cubeLift (CubeCat.wk L) ≫ cubeLift (h ≫ σ) ≫ g := by
    rw [← Category.assoc, ← cubeLift_comp, cubeLift_wk, cubeLift_comp, Category.assoc,
      ← Category.assoc (f := cubeLift h), ← cubeLift_comp]
  have hsnd : FreeDM.subst (cubeLift h) (CubeCat.snd K CubeCat.one 0) = CubeCat.snd L CubeCat.one 0 :=
    congrFun (CubeCat.pair_snd (CubeCat.wk L ≫ h) (CubeCat.snd L CubeCat.one)) 0
  have he0 : Face.subst (cubeLift h) (Face.eq0 (CubeCat.snd K CubeCat.one 0)) =
      Face.eq0 (CubeCat.snd L CubeCat.one 0) := by
    ext ρ; dsimp only [Face.subst, Face.eq0]; rw [← K3.eval_subst (σ := cubeLift h), hsnd]
  have he1 : Face.subst (cubeLift h) (Face.eq1 (CubeCat.snd K CubeCat.one 0)) =
      Face.eq1 (CubeCat.snd L CubeCat.one 0) := by
    ext ρ; dsimp only [Face.subst, Face.eq1]; rw [← K3.eval_subst (σ := cubeLift h), hsnd]
  have hp : Face.subst (cubeLift h) (Face.subst (CubeCat.wk K) (Face.subst σ ψ)) =
      Face.subst (CubeCat.wk L) (Face.subst (h ≫ σ) ψ) := by
    rw [face_subst_comp (cubeLift h), cubeLift_wk, ← face_subst_comp (CubeCat.wk L), face_subst_comp h]
  have hface_eq : Face.subst (cubeLift h)
      (Face.or (Face.or (Face.eq0 (CubeCat.snd K CubeCat.one 0)) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))
        (Face.subst (CubeCat.wk K) (Face.subst σ ψ))) =
      Face.or (Face.or (Face.eq0 (CubeCat.snd L CubeCat.one 0)) (Face.eq1 (CubeCat.snd L CubeCat.one 0)))
        (Face.subst (CubeCat.wk L) (Face.subst (h ≫ σ) ψ)) := by
    have hsor : ∀ {M N : CubeCat} (f : M ⟶ N) (a b : Face N.dim),
        Face.subst f (Face.or a b) = Face.or (Face.subst f a) (Face.subst f b) := fun _ _ _ => rfl
    rw [hsor, hsor, he0, he1, hp]
  have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one ⟶ I), g₁ = g₂ →
      ∀ (φ₁ φ₂ : Face (CubeCat.prod L CubeCat.one).dim), φ₁ = φ₂ →
      ∀ (t₁ : Tube B.fam g₁ φ₁) (t₂ : Tube B.fam g₂ φ₂), HEq t₁ t₂ →
      ∀ (b₁ : B.fam.fiber (CubeCat.face0 _ ≫ g₁)) (b₂ : B.fam.fiber (CubeCat.face0 _ ≫ g₂)), HEq b₁ b₂ →
      ∀ ha₁ ha₂, HEq (B.comp.comp g₁ φ₁ t₁ b₁ ha₁) (B.comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl _ _ ht _ _ hb _ _
    cases eq_of_heq ht; cases eq_of_heq hb; rfl
  refine hcomp_cong _ _ hbox _ _ hface_eq _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one ⟶ I), g₁ = g₂ →
        ∀ (φ₁ φ₂ : Face (CubeCat.prod L CubeCat.one).dim), φ₁ = φ₂ →
        ∀ (t₁ : Tube B.fam g₁ φ₁) (t₂ : Tube B.fam g₂ φ₂),
        (∀ {M} (τ : M ⟶ CubeCat.prod (CubeCat.prod L CubeCat.one) CubeCat.one)
          (hτ₁ : (Face.subst (CubeCat.wk _) φ₁).holds τ)
          (hτ₂ : (Face.subst (CubeCat.wk _) φ₂).holds τ), HEq (t₁.val τ hτ₁) (t₂.val τ hτ₂)) →
        HEq t₁ t₂ := by
      rintro _ _ rfl _ _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun τ hτ => eq_of_heq (hv τ hτ hτ))
    refine htube _ _ hbox _ _ hface_eq _ _ fun {M} τ hτ₁ hτ₂ => ?_
    dsimp only [Tube.pull]
    -- Compare pointwise by cases on `(j = 0) ∨ (j = 1)` vs `facePsi`!
    change (Face.or (Face.or (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd L CubeCat.one 0)))
        (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd L CubeCat.one 0))))
      (Face.subst (CubeCat.wk _) (Face.subst (CubeCat.wk L) (Face.subst (h ≫ σ) ψ)))).holds τ at hτ₂
    rcases (Face.holds_or_iff _ _ τ).mp hτ₂ with h01 | hψ
    · have h01_lhs : (Face.or (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0)))
          (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd K CubeCat.one 0)))).holds (τ ≫ cubeLift (cubeLift h)) := by
        rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
        · apply (Face.holds_or_iff _ _ _).mpr; left
          rw [Face.holds, face_subst_comp, Category.assoc, cubeLift_wk, ← Category.assoc,
            ← face_subst_comp (τ ≫ CubeCat.wk _), he0]
          rw [Face.holds, face_subst_comp] at h0; exact h0
        · apply (Face.holds_or_iff _ _ _).mpr; right
          rw [Face.holds, face_subst_comp, Category.assoc, cubeLift_wk, ← Category.assoc,
            ← face_subst_comp (τ ≫ CubeCat.wk _), he1]
          rw [Face.holds, face_subst_comp] at h1; exact h1
      dsimp only [PartialElem.union]
      simp only [(Face.eq_top_iff_mid _).mp h01_lhs, (Face.eq_top_iff_mid _).mp h01, ↓reduceDIte]
      rcases (Face.holds_or_iff _ _ τ).mp h01 with h0 | h1
      · have h0_lhs : (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0))).holds (τ ≫ cubeLift (cubeLift h)) := by
          rw [Face.holds, face_subst_comp, Category.assoc, cubeLift_wk, ← Category.assoc,
            ← face_subst_comp (τ ≫ CubeCat.wk _), he0]
          rw [Face.holds, face_subst_comp] at h0; exact h0
        simp only [(Face.eq_top_iff_mid _).mp h0_lhs, (Face.eq_top_iff_mid _).mp h0, ↓reduceDIte]
        dsimp only [PartialElem.ofTotal]
        rw [← B.fam.restr_comp, ← B.fam.restr_comp]
        have hcomm : (τ ≫ cubeLift (cubeLift h)) ≫ cubeLift (CubeCat.wk K) =
            (τ ≫ cubeLift (CubeCat.wk L)) ≫ cubeLift h := by
          rw [Category.assoc, ← cubeLift_comp, cubeLift_wk, cubeLift_comp, Category.assoc]
        refine (B.fam.restr_heq_of_eq hcomm _ _).trans ?_
        rw [B.fam.restr_comp, D.emap_restr]
        have heq : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
            ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂),
            HEq x₁ x₂ →
            HEq (B.fam.restr (τ ≫ cubeLift (CubeCat.wk L)) g₁ (D.emap g₁ h₁ x₁))
              (B.fam.restr (τ ≫ cubeLift (CubeCat.wk L)) g₂ (D.emap g₂ h₂ x₂)) := by
          rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
        exact heq _ _ (by rw [← Category.assoc, ← cubeLift_comp]) _ _ _ _
          (step2TFill_natural D h g ψ u a₀ hagree σ hφ_lift)
      · have h0_false_rhs : ¬ (Face.subst τ (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd L CubeCat.one 0)))).1 (fun _ => .mid) = true := by
          intro h0
          have h0' : (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd L CubeCat.one 0))).holds τ := (Face.eq_top_iff_mid _).mpr h0
          have h0'' := (Face.holds_subst_iff _ _ τ).mp h0'
          have h1'' := (Face.holds_subst_iff _ _ τ).mp h1
          rw [Face.holds, Face.eq_top_iff_mid] at h0'' h1''
          dsimp only [Face.subst, Face.eq0, Face.eq1] at h0'' h1''
          simp only [decide_eq_true_eq] at h0'' h1''
          rw [h0''] at h1''; cases h1''
        have h0_false_lhs : ¬ (Face.subst (τ ≫ cubeLift (cubeLift h)) (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0)))).1 (fun _ => .mid) = true := by
          intro h0
          apply h0_false_rhs
          rw [face_subst_comp, Category.assoc, cubeLift_wk, ← Category.assoc, ← face_subst_comp (τ ≫ CubeCat.wk _), he0] at h0
          rw [face_subst_comp]; exact h0
        simp only [h0_false_lhs, h0_false_rhs]
        dsimp only [PartialElem.ofTotal]
        change HEq (B.fam.restr _ ((cubeLift (CubeCat.wk K) ≫ cubeLift σ) ≫ g) _)
          (B.fam.restr _ ((cubeLift (CubeCat.wk L) ≫ cubeLift (h ≫ σ)) ≫ g) _)
        rw [← B.fam.restr_comp, ← B.fam.restr_comp]
        have hcomm : (τ ≫ cubeLift (cubeLift h)) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ =
            τ ≫ cubeLift (CubeCat.wk L) ≫ cubeLift (h ≫ σ) := by
          rw [Category.assoc, ← Category.assoc (f := cubeLift (cubeLift h)), ← cubeLift_comp, cubeLift_wk,
            cubeLift_comp, Category.assoc, ← cubeLift_comp]
        exact B.fam.restr_heq_of_eq hcomm g _
    · have hψ_lhs : (Face.subst (CubeCat.wk _) (Face.subst (CubeCat.wk K) (Face.subst σ ψ))).holds (τ ≫ cubeLift (cubeLift h)) := by
        rw [Face.holds, face_subst_comp, Category.assoc, cubeLift_wk, ← Category.assoc,
          ← face_subst_comp (τ ≫ CubeCat.wk _), hp]
        rw [Face.holds, face_subst_comp] at hψ; exact hψ
      have hcomm : (τ ≫ cubeLift (cubeLift h)) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ =
          τ ≫ cubeLift (CubeCat.wk L) ≫ cubeLift (h ≫ σ) := by
        rw [Category.assoc, ← Category.assoc (f := cubeLift (cubeLift h)), ← cubeLift_comp, cubeLift_wk,
          cubeLift_comp, Category.assoc, ← cubeLift_comp]
      have h2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
          HEq (u.val ρ₁ h₁).base (u.val ρ₂ h₂).base := by rintro _ _ rfl _ _; rfl
      rw [PartialElem.union_right _ _ _ _ hψ_lhs, PartialElem.union_right _ _ _ _ hψ]
      exact h2 _ _ hcomm _ _
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcast0 : ∀ (g' : CubeCat.prod K CubeCat.one ⟶ I)
        (hg' : (CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g = g'),
        HEq (B.fam.restr (cubeLift h) g' (cast (congrArg B.fam.fiber hg')
            (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g) a₀.base)))
          (B.fam.restr (cubeLift h) ((CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g)
            (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.face0 J ≫ g) a₀.base)) := by
      rintro _ rfl; rfl
    have hg0K : (CubeCat.wk K ≫ σ) ≫ CubeCat.face0 J ≫ g =
        CubeCat.face0 (CubeCat.prod K CubeCat.one) ≫ cubeLift (CubeCat.wk K) ≫ cubeLift σ ≫ g :=
      Eq.symm (by
        rw [← Category.assoc, face0_cubeLift, Category.assoc, ← Category.assoc (f := CubeCat.face0 K),
          face0_cubeLift]; rfl)
    refine (hcast0 _ hg0K).trans ?_
    rw [← B.fam.restr_comp]
    have hcomm : cubeLift h ≫ CubeCat.wk K ≫ σ = CubeCat.wk L ≫ h ≫ σ := by
      rw [← Category.assoc, cubeLift_wk, Category.assoc]
    exact B.fam.restr_heq_of_eq hcomm (CubeCat.face0 J ≫ g) a₀.base

/-- Step 3 helper: the partial homotopy fiber on `(σ*ψ) ∨ (σ*δ)` over `a₁'|_σ`. -/
private def step3PartialFiber {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ₁ : φ.holds (σ ≫ CubeCat.face1 J ≫ g)) :
    PartialFiber (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
      (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (𝟙 K)
      (B.fam.restr σ (CubeCat.face1 J ≫ g)
        (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
          (fun τ hτ => congrArg GlueElem.base (hagree τ hτ))))
      (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ)))) :=
  let hagree_B : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      B.fam.restr τ (CubeCat.face0 J ≫ g) a₀.base = (unglueTube D g ψ u).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree τ hτ)
  let a₁' : B.fam.fiber (CubeCat.face1 J ≫ g) := B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B
  let δ : Face J.dim := Face.forallOne (Face.subst g φ)
  let pfPsi : PartialFiber (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁)
      (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g)) (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁)
      (𝟙 K) (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁') (Face.subst σ ψ) :=
    { val := fun {L} τ hτ =>
        have hψ_τσ : ψ.holds (τ ≫ σ) := (Face.holds_subst_iff ψ σ τ).mp hτ
        { val := (u.at1.val (τ ≫ σ) hψ_τσ).face (𝟙 L) (Face.holds_comp τ hφ₁)
          path := B.fam.restr (CubeCat.wk L) ((τ ≫ σ) ≫ CubeCat.face1 J ≫ g) (u.at1.val (τ ≫ σ) hψ_τσ).base
          path0 := by
            dsimp only [HSFam.pull, GlueData.toFamMap]
            change B.fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ (τ ≫ σ) ≫ CubeCat.face1 J ≫ g) _ ≍ _
            rw [← B.fam.restr_comp]
            refine (B.fam.restr_heq_of_eq (CubeCat.face0_wk L) _ _).trans ?_
            rw [B.fam.restr_id]
            exact heq_of_eq ((u.at1.val (τ ≫ σ) hψ_τσ).coh (𝟙 L) (Face.holds_comp τ hφ₁) |>.trans
              (B.fam.restr_id _ _)).symm
          path1 := by
            dsimp only [HSFam.pull]
            change B.fam.restr (CubeCat.face1 L) (CubeCat.wk L ≫ (τ ≫ σ) ≫ CubeCat.face1 J ≫ g) _ ≍ _
            rw [← B.fam.restr_comp]
            refine (B.fam.restr_heq_of_eq (CubeCat.face1_wk L) _ _).trans ?_
            rw [B.fam.restr_id]
            change _ ≍ B.fam.restr τ (σ ≫ CubeCat.face1 J ≫ g) (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁')
            rw [← B.fam.restr_comp]
            exact heq_of_eq (B.comp.comp_face g ψ (unglueTube D g ψ u) a₀.base hagree_B (τ ≫ σ) hψ_τσ).symm }
      nat := fun {M L} h τ hτ => by
        have hψ_τσ : ψ.holds (τ ≫ σ) := (Face.holds_subst_iff ψ σ τ).mp hτ
        have hun := u.at1.nat h (τ ≫ σ) hψ_τσ
        have h2 : ∀ (b₁ b₂ : B.fam.fiber ((h ≫ τ) ≫ σ ≫ CubeCat.face1 J ≫ g)), b₁ = b₂ →
            ∀ (y₁ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (h ≫ τ) b₁)
              (y₂ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (h ≫ τ) b₂),
            y₁.val = y₂.val → y₁.path = y₂.path → HEq y₁ y₂ := by
          rintro _ _ rfl _ _ hv hp; exact heq_of_eq (FiberElem.ext hv hp)
        refine h2 _ _ (B.fam.restr_comp h τ (σ ≫ CubeCat.face1 J ≫ g) (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁')).symm _ _ ?_ ?_
        · dsimp only [FiberElem.restr, GlueData.toHSFam]
          have h1 := (u.at1.val (τ ≫ σ) hψ_τσ).face_nat h (𝟙 L) (Face.holds_comp τ hφ₁)
          exact h1.trans (congrArg (fun x => x.face (𝟙 M) (Face.holds_comp (h ≫ τ) hφ₁)) hun)
        · dsimp only [FiberElem.restr, HSFam.pull]
          refine eq_of_heq ((cast_heq _ _).trans ?_)
          change B.fam.restr (cubeLift h) (CubeCat.wk L ≫ (τ ≫ σ) ≫ CubeCat.face1 J ≫ g) _ ≍ _
          rw [← B.fam.restr_comp]
          refine (B.fam.restr_heq_of_eq (cubeLift_wk h) _ _).trans ?_
          rw [B.fam.restr_comp]
          exact heq_of_eq (congrArg (B.fam.restr (CubeCat.wk M) _) (congrArg GlueElem.base hun)) }
  let pfDelta : PartialFiber (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁)
      (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g)) (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁)
      (𝟙 K) (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁') (Face.subst σ δ) :=
    { val := fun {L} τ hτ =>
        have hδ_τσ : δ.holds (τ ≫ σ) := (Face.holds_subst_iff δ σ τ).mp hτ
        { val := step2T1 D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)
          path := step2Omega D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)
          path0 := step2Omega_face0 D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)
          path1 := (step2Omega_face1 D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)).trans
            (heq_of_eq (B.fam.restr_comp τ σ (CubeCat.face1 J ≫ g) a₁')) }
      nat := fun {M L} h τ hτ => by
        have hδ_τσ : δ.holds (τ ≫ σ) := (Face.holds_subst_iff δ σ τ).mp hτ
        have h2 : ∀ (b₁ b₂ : B.fam.fiber ((h ≫ τ) ≫ σ ≫ CubeCat.face1 J ≫ g)), b₁ = b₂ →
            ∀ (y₁ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (h ≫ τ) b₁)
              (y₂ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (h ≫ τ) b₂),
            y₁.val = y₂.val → y₁.path = y₂.path → HEq y₁ y₂ := by
          rintro _ _ rfl _ _ hv hp; exact heq_of_eq (FiberElem.ext hv hp)
        refine h2 _ _ (B.fam.restr_comp h τ (σ ≫ CubeCat.face1 J ≫ g) (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁')).symm _ _ ?_ ?_
        · exact step2T1_natural D h g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)
        · dsimp only [FiberElem.restr, HSFam.pull]
          refine eq_of_heq ((cast_heq _ _).trans ?_)
          change B.fam.restr (cubeLift h) (CubeCat.wk L ≫ (τ ≫ σ) ≫ CubeCat.face1 J ≫ g) _ ≍ _
          rw [step2Omega_natural D h g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ)]
          exact cast_heq _ _ }
  have hcompat : ∀ {L : CubeCat} (τ : L ⟶ K) (hψ' : (Face.subst σ ψ).holds τ) (hδ' : (Face.subst σ δ).holds τ),
      pfPsi.val τ hψ' = pfDelta.val τ hδ' := fun {L} τ hψ' hδ' => by
    have hψ_τσ : ψ.holds (τ ≫ σ) := (Face.holds_subst_iff ψ σ τ).mp hψ'
    have hδ_τσ : δ.holds (τ ≫ σ) := (Face.holds_subst_iff δ σ τ).mp hδ'
    apply FiberElem.ext
    · exact (step2T1_psi D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ) hψ_τσ).symm
    · exact (step2Omega_psi D g ψ u a₀ hagree (τ ≫ σ) (holds_lift_of_forallOne g hδ_τσ) hψ_τσ).symm
  PartialFiber.union pfPsi pfDelta hcompat

/-- Step 3: extend the partial fiber on `(σ*ψ) ∨ (σ*δ)` over `a₁'|_σ` using `D.eextend`
    for any `σ : K ⟶ J` where `φ` holds on `σ ≫ face1 J ≫ g`. -/
private def step3Extend {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ₁ : φ.holds (σ ≫ CubeCat.face1 J ≫ g)) :
    FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
      (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (𝟙 K)
      (B.fam.restr σ (CubeCat.face1 J ≫ g)
        (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
          (fun τ hτ => congrArg GlueElem.base (hagree τ hτ)))) :=
  D.eextend (σ ≫ CubeCat.face1 J ≫ g) hφ₁
    (B.fam.restr σ (CubeCat.face1 J ≫ g)
      (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
        (fun τ hτ => congrArg GlueElem.base (hagree τ hτ))))
    (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ))))
    (step3PartialFiber D g ψ u a₀ hagree σ hφ₁)

/-- On `ψ`, `step3Extend` strictly agrees with `(u.at1.face, refl u.at1.base)`! -/
private theorem step3Extend_psi {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ₁ : φ.holds (σ ≫ CubeCat.face1 J ≫ g)) (hψ : ψ.holds σ) :
    (step3Extend D g ψ u a₀ hagree σ hφ₁).val = (u.at1.val σ hψ).face (𝟙 K) hφ₁ ∧
    (step3Extend D g ψ u a₀ hagree σ hφ₁).path =
      B.fam.restr (CubeCat.wk K) (σ ≫ CubeCat.face1 J ≫ g) (u.at1.val σ hψ).base := by
  dsimp only [step3Extend]
  have hψ1 : (Face.subst σ ψ).holds (𝟙 K) :=
    (Face.holds_subst_iff ψ σ (𝟙 K)).mpr (by rw [Category.id_comp]; exact hψ)
  have hor1 : (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ)))).holds (𝟙 K) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl hψ1)
  have hef := D.eextend_face (σ ≫ CubeCat.face1 J ≫ g) hφ₁
    (B.fam.restr σ (CubeCat.face1 J ≫ g)
      (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
        (fun τ hτ => congrArg GlueElem.base (hagree τ hτ))))
    (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ))))
    (step3PartialFiber D g ψ u a₀ hagree σ hφ₁) (𝟙 K) hor1
  dsimp only [step3PartialFiber, PartialFiber.union] at hef
  simp only [(Face.eq_top_iff_mid _).mp hψ1, ↓reduceDIte] at hef
  constructor
  · have hv := congrArg FiberElem.val hef
    dsimp only [FiberElem.restr, GlueData.toHSFam] at hv
    rw [D.trestr_id] at hv
    exact hv
  · have hp := congrArg FiberElem.path hef
    dsimp only [FiberElem.restr, HSFam.pull] at hp
    refine eq_of_heq (?_ : HEq _ _)
    rw [← B.fam.restr_id (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
      (D.eextend (σ ≫ CubeCat.face1 J ≫ g) hφ₁ _ _ (step3PartialFiber D g ψ u a₀ hagree σ hφ₁)).path]
    refine (B.fam.restr_heq_of_eq (by
        apply CubeCat.prod_hom_ext
        · dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst, Category.comp_id]; rfl
        · dsimp only [cubeLift]; rw [CubeCat.pair_snd]; rfl :
        𝟙 (CubeCat.prod K CubeCat.one) = cubeLift (𝟙 K)) _ _).trans ?_
    exact (cast_heq _ _).symm.trans (heq_of_eq hp)

/-- Naturality of `step3Extend` under precomposition `h : L ⟶ K`. -/
private theorem step3Extend_natural {L K J : CubeCat} (h : L ⟶ K)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hφ₁ : φ.holds (σ ≫ CubeCat.face1 J ≫ g)) :
    D.trestr h (σ ≫ CubeCat.face1 J ≫ g) hφ₁ (step3Extend D g ψ u a₀ hagree σ hφ₁).val =
      (step3Extend D g ψ u a₀ hagree (h ≫ σ) (Face.holds_comp h hφ₁)).val ∧
    B.fam.restr (cubeLift h) (CubeCat.wk K ≫ σ ≫ CubeCat.face1 J ≫ g)
      (step3Extend D g ψ u a₀ hagree σ hφ₁).path =
      cast (congrArg B.fam.fiber (by rw [← Category.assoc (f := cubeLift h), cubeLift_wk]; rfl))
        (step3Extend D g ψ u a₀ hagree (h ≫ σ) (Face.holds_comp h hφ₁)).path := by
  dsimp only [step3Extend]
  have hnat := D.eextend_natural h (σ ≫ CubeCat.face1 J ≫ g) hφ₁
    (B.fam.restr σ (CubeCat.face1 J ≫ g)
      (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base (fun τ hτ => congrArg GlueElem.base (hagree τ hτ))))
    (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ))))
    (step3PartialFiber D g ψ u a₀ hagree σ hφ₁)
  have hext_cong : ∀ (b₁ b₂ : B.fam.fiber ((h ≫ σ) ≫ CubeCat.face1 J ≫ g)), b₁ = b₂ →
      ∀ (χ₁ χ₂ : Face L.dim), χ₁ = χ₂ →
      ∀ (p₁ : PartialFiber (D.toHSFam ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
          (B.fam.pull ((h ≫ σ) ≫ CubeCat.face1 J ≫ g))
          (D.toFamMap ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁)) (𝟙 L) b₁ χ₁)
        (p₂ : PartialFiber (D.toHSFam ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
          (B.fam.pull ((h ≫ σ) ≫ CubeCat.face1 J ≫ g))
          (D.toFamMap ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁)) (𝟙 L) b₂ χ₂),
      (∀ {M} (τ : M ⟶ L) (hτ₁ : χ₁.holds τ) (hτ₂ : χ₂.holds τ),
        (p₁.val τ hτ₁).val = (p₂.val τ hτ₂).val ∧ (p₁.val τ hτ₁).path = (p₂.val τ hτ₂).path) →
      (D.eextend ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁) b₁ χ₁ p₁).val =
        (D.eextend ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁) b₂ χ₂ p₂).val ∧
      (D.eextend ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁) b₁ χ₁ p₁).path =
        (D.eextend ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁) b₂ χ₂ p₂).path := by
    rintro _ _ rfl _ _ rfl p₁ p₂ hp
    have : p₁ = p₂ := CubicalEquiv.PartialFiber.ext fun τ hτ => FiberElem.ext (hp τ hτ hτ).1 (hp τ hτ hτ).2
    subst this; exact ⟨rfl, rfl⟩
  have hχ : Face.subst h (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ)))) =
      Face.or (Face.subst (h ≫ σ) ψ) (Face.subst (h ≫ σ) (Face.forallOne (Face.subst g φ))) := by
    have hsor : ∀ {M N : CubeCat} (f : M ⟶ N) (a b : Face N.dim),
        Face.subst f (Face.or a b) = Face.or (Face.subst f a) (Face.subst f b) := fun _ _ _ => rfl
    rw [hsor, face_subst_comp, face_subst_comp]
  let u' : PartialFiber (D.toHSFam ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
      (B.fam.pull ((h ≫ σ) ≫ CubeCat.face1 J ≫ g))
      (D.toFamMap ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
      (𝟙 L)
      (B.fam.restr h (σ ≫ CubeCat.face1 J ≫ g)
        (B.fam.restr σ (CubeCat.face1 J ≫ g)
          (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base (fun τ hτ => congrArg GlueElem.base (hagree τ hτ)))))
      (Face.subst h (Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g φ))))) :=
    { val := fun τ hτ =>
        let x := (step3PartialFiber D g ψ u a₀ hagree σ hφ₁).val (τ ≫ h) ((Face.holds_subst_iff _ h τ).mp hτ)
        { val := x.val
          path := x.path
          path0 := x.path0
          path1 := x.path1.trans (heq_of_eq (B.fam.restr_comp τ h _ _)) }
      nat := fun {M N} h' τ hτ => by
        have hτh := (Face.holds_subst_iff _ h (h' ≫ τ)).mp (Face.holds_comp h' hτ)
        have hun := (step3PartialFiber D g ψ u a₀ hagree σ hφ₁).nat h' (τ ≫ h) ((Face.holds_subst_iff _ h τ).mp hτ)
        have h1v : ∀ (g₁ g₂ : M ⟶ K), g₁ = g₂ → ∀ (b₁ : B.fam.fiber (g₁ ≫ σ ≫ CubeCat.face1 J ≫ g))
            (b₂ : B.fam.fiber (g₂ ≫ σ ≫ CubeCat.face1 J ≫ g)), HEq b₁ b₂ →
            ∀ (x₁ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) g₁ b₁)
              (x₂ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) g₂ b₂),
            HEq x₁ x₂ → HEq x₁.val x₂.val := by
          rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
        have h1p : ∀ (g₁ g₂ : M ⟶ K), g₁ = g₂ → ∀ (b₁ : B.fam.fiber (g₁ ≫ σ ≫ CubeCat.face1 J ≫ g))
            (b₂ : B.fam.fiber (g₂ ≫ σ ≫ CubeCat.face1 J ≫ g)), HEq b₁ b₂ →
            ∀ (x₁ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) g₁ b₁)
              (x₂ : FiberElem (D.toHSFam (σ ≫ CubeCat.face1 J ≫ g) hφ₁) (B.fam.pull (σ ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap (σ ≫ CubeCat.face1 J ≫ g) hφ₁) g₂ b₂),
            HEq x₁ x₂ → HEq x₁.path x₂.path := by
          rintro _ _ rfl _ _ hb _ _ hx; cases eq_of_heq hb; cases eq_of_heq hx; rfl
        have hv := h1v _ _ rfl _ _ (heq_of_eq (B.fam.restr_comp h' (τ ≫ h) (σ ≫ CubeCat.face1 J ≫ g) _).symm) _ _ hun
        have hp := (cast_heq _ _).symm.trans (h1p _ _ rfl _ _ (heq_of_eq (B.fam.restr_comp h' (τ ≫ h) (σ ≫ CubeCat.face1 J ≫ g) _).symm) _ _ hun)
        have h2 : ∀ (b₁ b₂ : B.fam.fiber (h' ≫ τ ≫ (h ≫ σ) ≫ CubeCat.face1 J ≫ g)), b₁ = b₂ →
            ∀ (y₁ : FiberElem (D.toHSFam ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
                (B.fam.pull ((h ≫ σ) ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁)) (h' ≫ τ) b₁)
              (y₂ : FiberElem (D.toHSFam ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁))
                (B.fam.pull ((h ≫ σ) ≫ CubeCat.face1 J ≫ g))
                (D.toFamMap ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) (Face.holds_comp h hφ₁)) (h' ≫ τ) b₂),
            y₁.val = y₂.val → y₁.path = y₂.path → HEq y₁ y₂ := by
          rintro _ _ rfl _ _ hv' hp'; exact heq_of_eq (FiberElem.ext hv' hp')
        exact h2 _ _ (B.fam.restr_comp h' τ ((h ≫ σ) ≫ CubeCat.face1 J ≫ g) _).symm _ _
          (eq_of_heq hv) (eq_of_heq ((cast_heq _ _).trans hp)) }
  have hec := hext_cong _ _ (B.fam.restr_comp h σ (CubeCat.face1 J ≫ g) _).symm _ _ hχ u'
    (step3PartialFiber D g ψ u a₀ hagree (h ≫ σ) (Face.holds_comp h hφ₁))
    fun {M} τ hτ₁ hτ₂ => by
      dsimp only [u', step3PartialFiber, PartialFiber.union]
      have hcond : (Face.subst (τ ≫ h) (Face.subst σ ψ)).1 (fun _ => .mid) =
          (Face.subst τ (Face.subst (h ≫ σ) ψ)).1 (fun _ => .mid) := by
        rw [face_subst_comp, face_subst_comp]; rfl
      by_cases hc : (Face.subst (τ ≫ h) (Face.subst σ ψ)).1 (fun _ => .mid) = true
      · have hc' : (Face.subst τ (Face.subst (h ≫ σ) ψ)).1 (fun _ => .mid) = true := hcond ▸ hc
        simp only [hc, hc', ↓reduceDIte]
        exact ⟨rfl, rfl⟩
      · have hc' : ¬ (Face.subst τ (Face.subst (h ≫ σ) ψ)).1 (fun _ => .mid) = true := fun h' => hc (hcond.symm ▸ h')
        simp only [hc, hc']
        exact ⟨rfl, rfl⟩
  constructor
  · exact hnat.1.trans hec.1
  · have hp := hnat.2.trans hec.2
    dsimp only [FiberElem.restr, HSFam.pull] at hp
    exact eq_of_heq ((cast_heq _ _).symm.trans ((heq_of_eq hp).trans (cast_heq _ _).symm))

/-- Step 4: final Kan composition in `B` along `wk J ≫ face1 J ≫ g` with base `a₁'`,
    tube `rev(α)` on `φ₁` and `refl(a₁')` on `ψ`, yielding `b₁ : B(face1 J ≫ g)`
    strictly matching `e(t₁)` on `φ₁` and `u₁.base` on `ψ`! -/
private def step4B1 {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ) :
    B.fam.fiber (CubeCat.face1 J ≫ g) :=
  let hagree_B : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      B.fam.restr τ (CubeCat.face0 J ≫ g) a₀.base = (unglueTube D g ψ u).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree τ hτ)
  let a₁' : B.fam.fiber (CubeCat.face1 J ≫ g) := B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B
  let φ₁ : Face J.dim := Face.subst (CubeCat.face1 J ≫ g) φ
  let g_line : CubeCat.prod J CubeCat.one ⟶ I := CubeCat.wk J ≫ CubeCat.face1 J ≫ g
  let sidePhi : PartialElem B.fam g_line (Face.subst (CubeCat.wk J) φ₁) :=
    { val := fun {K} τ hτ =>
        have hφ_τ : φ.holds ((τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) := by
          have h1 := (Face.holds_subst_iff φ₁ (CubeCat.wk J) τ).mp hτ
          exact (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) (τ ≫ CubeCat.wk J)).mp h1
        let sec : K ⟶ CubeCat.prod K CubeCat.one :=
          CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
        have hsec : sec ≫ CubeCat.wk K ≫ (τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g = τ ≫ g_line := by
          dsimp only [sec, g_line, CubeCat.wk]
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc]
        cast (congrArg B.fam.fiber hsec)
          (B.fam.restr sec (CubeCat.wk K ≫ (τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g)
            (step3Extend D g ψ u a₀ hagree (τ ≫ CubeCat.wk J) hφ_τ).path)
      nat := fun {L K} h τ hτ => by
        have hφ_τ : φ.holds ((τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) :=
          (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) (τ ≫ CubeCat.wk J)).mp
            ((Face.holds_subst_iff φ₁ (CubeCat.wk J) τ).mp hτ)
        let secK : K ⟶ CubeCat.prod K CubeCat.one :=
          CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
        let secL : L ⟶ CubeCat.prod L CubeCat.one :=
          CubeCat.pair (𝟙 L) ((h ≫ τ) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev)
        have hsec_eq : secL ≫ cubeLift h = h ≫ secK := by
          dsimp only [secL, secK]; rw [Category.assoc (f := h)]; exact pair_comp_cubeLift h _
        have hsecK : secK ≫ CubeCat.wk K ≫ (τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g = τ ≫ g_line := by
          dsimp only [secK, g_line, CubeCat.wk]
          rw [← Category.assoc, CubeCat.pair_fst, Category.id_comp, Category.assoc]
        refine eq_of_heq ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hcast : ∀ (g' : K ⟶ I) (hg' : secK ≫ CubeCat.wk K ≫ (τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g = g'),
            HEq (B.fam.restr h g' (cast (congrArg B.fam.fiber hg')
                (B.fam.restr secK _ (step3Extend D g ψ u a₀ hagree (τ ≫ CubeCat.wk J) hφ_τ).path)))
              (B.fam.restr (h ≫ secK) _ (step3Extend D g ψ u a₀ hagree (τ ≫ CubeCat.wk J) hφ_τ).path) := by
          rintro _ rfl; exact heq_of_eq (B.fam.restr_comp h secK _ _).symm
        refine (hcast (τ ≫ g_line) hsecK).trans ?_
        refine (B.fam.restr_heq_of_eq hsec_eq.symm _ _).trans ?_
        refine (heq_of_eq (B.fam.restr_comp secL (cubeLift h) _ _)).trans ?_
        have hsn := (step3Extend_natural D h g ψ u a₀ hagree (τ ≫ CubeCat.wk J) hφ_τ).2
        refine (heq_of_eq (congrArg (B.fam.restr secL _) hsn)).trans ?_
        have hrc : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ I), g₁ = g₂ →
            ∀ (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂), HEq x₁ x₂ →
            HEq (B.fam.restr secL g₁ x₁) (B.fam.restr secL g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact hrc _ _ (by rw [← Category.assoc (f := cubeLift h), cubeLift_wk]; rfl) _ _ (cast_heq _ _) }
  let sidePsi : PartialElem B.fam g_line (Face.subst (CubeCat.wk J) ψ) :=
    PartialElem.ofTotal B.fam g_line _ (B.fam.restr (CubeCat.wk J) (CubeCat.face1 J ≫ g) a₁')
  have hcompat : ∀ {K : CubeCat} (τ : K ⟶ CubeCat.prod J CubeCat.one)
      (hφ' : (Face.subst (CubeCat.wk J) φ₁).holds τ)
      (hψ' : (Face.subst (CubeCat.wk J) ψ).holds τ),
      sidePhi.val τ hφ' = sidePsi.val τ hψ' := fun {K} τ hφ' hψ' => by
    dsimp only [sidePhi, sidePsi, PartialElem.ofTotal]
    have hφ_τ : φ.holds ((τ ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) :=
      (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) (τ ≫ CubeCat.wk J)).mp
        ((Face.holds_subst_iff φ₁ (CubeCat.wk J) τ).mp hφ')
    have hψ_τ : ψ.holds (τ ≫ CubeCat.wk J) := (Face.holds_subst_iff ψ (CubeCat.wk J) τ).mp hψ'
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    rw [(step3Extend_psi D g ψ u a₀ hagree (τ ≫ CubeCat.wk J) hφ_τ hψ_τ).2, ← B.fam.restr_comp]
    have hsec_wk : CubeCat.pair (𝟙 K) (τ ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) ≫ CubeCat.wk K = 𝟙 K :=
      CubeCat.pair_fst ..
    refine (B.fam.restr_heq_of_eq hsec_wk _ _).trans ?_
    rw [B.fam.restr_id, ← B.fam.restr_comp]
    exact heq_of_eq (B.comp.comp_face g ψ (unglueTube D g ψ u) a₀.base hagree_B (τ ≫ CubeCat.wk J) hψ_τ).symm
  let tube : Tube B.fam g_line (Face.or φ₁ ψ) :=
    { val := fun τ hτ => (PartialElem.union sidePhi sidePsi hcompat).val τ hτ
      nat := fun h τ hτ => (PartialElem.union sidePhi sidePsi hcompat).nat h τ hτ }
  let base : B.fam.fiber (CubeCat.face0 J ≫ g_line) :=
    cast (congrArg B.fam.fiber (by dsimp only [g_line]; rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])) a₁'
  have hagree_s4 : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : (Face.or φ₁ ψ).holds σ),
      B.fam.restr σ (CubeCat.face0 J ≫ g_line) base = tube.at0.val σ hσ := fun {K} σ hσ => by
    dsimp only [base, tube, Tube.at0]
    refine eq_of_heq ?_
    have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = g'),
        HEq (B.fam.restr σ g' (cast (congrArg B.fam.fiber hg') a₁'))
          (B.fam.restr σ (CubeCat.face1 J ≫ g) a₁') := by rintro _ rfl; rfl
    refine (hcast _ (by dsimp only [g_line]; rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])).trans ?_
    rcases (Face.holds_or_iff φ₁ ψ σ).mp hσ with hφ' | hψ'
    · have hφ0 : (Face.subst (CubeCat.wk J) φ₁).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hφ'
      rw [PartialElem.union_left _ _ _ _ hφ0]
      dsimp only [sidePhi]
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hsec1 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face0 J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
          CubeCat.face1 K := by
        apply CubeCat.prod_hom_ext
        · dsimp only [CubeCat.face1]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
        · dsimp only [CubeCat.face1, CubeCat.face0]
          rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, ← Category.assoc (f := CubeCat.pair _ _),
            CubeCat.pair_snd, Category.assoc, CubeCat.i0_rev]
          funext _; rfl
      refine (?_ : HEq _ _).trans (B.fam.restr_heq_of_eq hsec1.symm _ _)
      have hφ_σ0 : φ.holds (((σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) :=
        (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) ((σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J)).mp
          ((Face.holds_subst_iff φ₁ (CubeCat.wk J) (σ ≫ CubeCat.face0 J)).mp hφ0)
      have hp1 := (step3Extend D g ψ u a₀ hagree ((σ ≫ CubeCat.face0 J) ≫ CubeCat.wk J) hφ_σ0).path1
      dsimp only [HSFam.pull] at hp1
      refine (?_ : HEq _ _).trans hp1.symm
      exact B.fam.restr_heq_of_eq (Eq.symm (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id])) _ a₁'
    · have hψ0 : (Face.subst (CubeCat.wk J) ψ).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact hψ'
      rw [PartialElem.union_right _ _ _ _ hψ0]
      dsimp only [sidePsi, PartialElem.ofTotal]
      rw [← B.fam.restr_comp]
      exact B.fam.restr_heq_of_eq (Eq.symm (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id])) _ a₁'
  cast (congrArg B.fam.fiber (by dsimp only [g_line]; rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]))
    (B.comp.comp g_line (Face.or φ₁ ψ) tube base hagree_s4)

/-- Step 4 coherence: on `φ₁`, `step4B1` strictly equals `e(t₁)`! -/
private theorem step4B1_coh {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hσ : φ.holds (σ ≫ CubeCat.face1 J ≫ g)) :
    D.emap (σ ≫ CubeCat.face1 J ≫ g) hσ (step3Extend D g ψ u a₀ hagree σ hσ).val =
      B.fam.restr σ (CubeCat.face1 J ≫ g) (step4B1 D g ψ u a₀ hagree) := by
  symm
  dsimp only [step4B1]
  have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g)),
      HEq (B.fam.restr σ g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr σ (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast (CubeCat.face1 J ≫ g) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_)
  have hφ₁ : (Face.subst (CubeCat.face1 J ≫ g) φ).holds σ := (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) σ).mpr hσ
  have hor : (Face.or (Face.subst (CubeCat.face1 J ≫ g) φ) ψ).holds σ :=
    (Face.holds_or_iff _ _ σ).mpr (Or.inl hφ₁)
  rw [B.comp.comp_face _ _ _ _ _ σ hor]
  dsimp only [Tube.at1]
  have hφ1_top : (Face.subst (CubeCat.wk J) (Face.subst (CubeCat.face1 J ≫ g) φ)).holds (σ ≫ CubeCat.face1 J) := by
    rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hφ₁
  dsimp only [PartialElem.union]
  simp only [(Face.eq_top_iff_mid _).mp hφ1_top, ↓reduceDIte]
  refine (cast_heq _ _).trans ?_
  have hsec0 : CubeCat.pair (𝟙 K) ((σ ≫ CubeCat.face1 J) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
      CubeCat.face0 K := by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.face0]; rw [CubeCat.pair_fst, CubeCat.pair_fst]
    · dsimp only [CubeCat.face0, CubeCat.face1]
      rw [CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, ← Category.assoc (f := CubeCat.pair _ _),
        CubeCat.pair_snd, Category.assoc, CubeCat.i1_rev]
      funext _; rfl
  refine (B.fam.restr_heq_of_eq hsec0 _ _).trans ?_
  have hφ_σ1 : φ.holds (((σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) :=
    (Face.holds_subst_iff φ (CubeCat.face1 J ≫ g) ((σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J)).mp
      ((Face.holds_subst_iff (Face.subst (CubeCat.face1 J ≫ g) φ) (CubeCat.wk J) (σ ≫ CubeCat.face1 J)).mp hφ1_top)
  have hp0 := (step3Extend D g ψ u a₀ hagree ((σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J) hφ_σ1).path0
  dsimp only [HSFam.pull, GlueData.toFamMap] at hp0
  refine hp0.trans ?_
  have hσ_eq : (σ ≫ CubeCat.face1 J) ≫ CubeCat.wk J = σ := by
    rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]
  have h2 : ∀ (ρ₁ ρ₂ : K ⟶ J), ρ₁ = ρ₂ →
      ∀ (h₁ : φ.holds (ρ₁ ≫ CubeCat.face1 J ≫ g)) (h₂ : φ.holds (ρ₂ ≫ CubeCat.face1 J ≫ g)),
      HEq (D.emap (ρ₁ ≫ CubeCat.face1 J ≫ g) h₁ (step3Extend D g ψ u a₀ hagree ρ₁ h₁).val)
        (D.emap (ρ₂ ≫ CubeCat.face1 J ≫ g) h₂ (step3Extend D g ψ u a₀ hagree ρ₂ h₂).val) := by
    rintro _ _ rfl _ _; rfl
  exact h2 _ _ hσ_eq hφ_σ1 hσ

/-- Step 4 face agreement: on `ψ`, `step4B1` strictly equals `u.at1.base`! -/
private theorem step4B1_psi {K J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (σ : K ⟶ J) (hψ : ψ.holds σ) :
    B.fam.restr σ (CubeCat.face1 J ≫ g) (step4B1 D g ψ u a₀ hagree) = (u.at1.val σ hψ).base := by
  dsimp only [step4B1]
  have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g)),
      HEq (B.fam.restr σ g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr σ (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine eq_of_heq ((hcast (CubeCat.face1 J ≫ g) (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_)
  have hor : (Face.or (Face.subst (CubeCat.face1 J ≫ g) φ) ψ).holds σ :=
    (Face.holds_or_iff _ _ σ).mpr (Or.inr hψ)
  rw [B.comp.comp_face _ _ _ _ _ σ hor]
  dsimp only [Tube.at1]
  have hψ1_top : (Face.subst (CubeCat.wk J) ψ).holds (σ ≫ CubeCat.face1 J) := by
    rw [Face.holds, face_subst_comp, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact hψ
  rw [PartialElem.union_right _ _ _ _ hψ1_top]
  dsimp only [PartialElem.ofTotal]
  rw [← B.fam.restr_comp]
  refine (B.fam.restr_heq_of_eq (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]) _ _).trans ?_
  exact heq_of_eq (B.comp.comp_face g ψ (unglueTube D g ψ u) a₀.base
    (fun τ hτ => congrArg GlueElem.base (hagree τ hτ)) σ hψ)

/-- Helper: naturality of `step3Extend` with respect to pulling back the whole box `(g, ψ, u, a₀)` along `h : K ⟶ J`! -/
private theorem step3Extend_box_natural {L K J : CubeCat} (h : K ⟶ J)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (a₀' : GlueElem D (CubeCat.face0 K ≫ cubeLift h ≫ g))
    (ha₀' : HEq a₀' (a₀.restr h (CubeCat.face0 J ≫ g)))
    (hagree' : ∀ {M : CubeCat} (τ : M ⟶ K) (hτ : (Face.subst h ψ).holds τ),
      a₀'.restr τ (CubeCat.face0 K ≫ cubeLift h ≫ g) = (u.pull h).at0.val τ hτ)
    (σ : L ⟶ K) (hσ : φ.holds (σ ≫ CubeCat.face1 K ≫ cubeLift h ≫ g)) :
    HEq (step3Extend D g ψ u a₀ hagree (σ ≫ h) (by
          have h1 : CubeCat.face1 K ≫ cubeLift h ≫ g = h ≫ CubeCat.face1 J ≫ g := by
            rw [← Category.assoc, face1_cubeLift, Category.assoc]
          rw [Category.assoc, ← h1]; exact hσ)).val
        (step3Extend D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h) a₀' hagree' σ hσ).val ∧
    HEq (step3Extend D g ψ u a₀ hagree (σ ≫ h) (by
          have h1 : CubeCat.face1 K ≫ cubeLift h ≫ g = h ≫ CubeCat.face1 J ≫ g := by
            rw [← Category.assoc, face1_cubeLift, Category.assoc]
          rw [Category.assoc, ← h1]; exact hσ)).path
        (step3Extend D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h) a₀' hagree' σ hσ).path := by
  have h1 : CubeCat.face1 K ≫ cubeLift h ≫ g = h ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  have hσ_eq : (σ ≫ h) ≫ CubeCat.face1 J ≫ g = σ ≫ CubeCat.face1 K ≫ cubeLift h ≫ g := by
    rw [Category.assoc, ← h1]
  have hagree_B : ∀ {M : CubeCat} (τ : M ⟶ J) (hτ : ψ.holds τ),
      B.fam.restr τ (CubeCat.face0 J ≫ g) a₀.base = (unglueTube D g ψ u).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree τ hτ)
  have hagree_B' : ∀ {M : CubeCat} (τ : M ⟶ K) (hτ : (Face.subst h ψ).holds τ),
      B.fam.restr τ (CubeCat.face0 K ≫ cubeLift h ≫ g) a₀'.base = (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree' τ hτ)
  have ha₁_nat : HEq (B.fam.restr (σ ≫ h) (CubeCat.face1 J ≫ g) (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B))
      (B.fam.restr σ (CubeCat.face1 K ≫ cubeLift h ≫ g)
        (B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) a₀'.base hagree_B')) := by
    rw [B.fam.restr_comp]
    have hbn := B.comp.comp_natural h g ψ (unglueTube D g ψ u) a₀.base hagree_B
    have hcong_B : ∀ (b₁ b₂ : B.fam.fiber (CubeCat.face0 K ≫ cubeLift h ≫ g)), b₁ = b₂ →
        ∀ ha₁ ha₂, B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₁ ha₁ =
          B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₂ ha₂ := by
      rintro _ _ rfl _ _; rfl
    have hb0 : cast (congrArg B.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_cubeLift, Category.assoc])))
        (B.fam.restr h (CubeCat.face0 J ≫ g) a₀.base) = a₀'.base := by
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hgb : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
          HEq x₁ x₂ → HEq x₁.base x₂.base := by rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact (hgb _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) a₀' (a₀.restr h _) ha₀').symm
    have hbn' : HEq (B.fam.restr h (CubeCat.face1 J ≫ g) (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B))
        (B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) a₀'.base hagree_B') :=
      hbn.trans (heq_of_eq (hcong_B _ _ hb0 _ _))
    have hrc : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
        HEq x₁ x₂ → HEq (B.fam.restr σ g₁ x₁) (B.fam.restr σ g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hrc _ _ h1.symm _ _ hbn'
  have hface_eq : Face.or (Face.subst (σ ≫ h) ψ) (Face.subst (σ ≫ h) (Face.forallOne (Face.subst g φ))) =
      Face.or (Face.subst σ (Face.subst h ψ)) (Face.subst σ (Face.forallOne (Face.subst (cubeLift h ≫ g) φ))) := by
    rw [face_subst_comp σ h ψ]
    have hd : Face.subst (σ ≫ h) (Face.forallOne (Face.subst g φ)) =
        Face.subst σ (Face.forallOne (Face.subst (cubeLift h ≫ g) φ)) := by
      rw [← face_subst_comp σ h, Face.forallOne_subst h, face_subst_comp (cubeLift h) g φ]
    rw [hd]
  have hext_cong : ∀ (g₁ g₂ : L ⟶ I), g₁ = g₂ → ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂)
      (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂), HEq b₁ b₂ →
      ∀ (χ₁ χ₂ : Face L.dim), χ₁ = χ₂ →
      ∀ (p₁ : PartialFiber (D.toHSFam g₁ h₁) (B.fam.pull g₁) (D.toFamMap g₁ h₁) (𝟙 L) b₁ χ₁)
        (p₂ : PartialFiber (D.toHSFam g₂ h₂) (B.fam.pull g₂) (D.toFamMap g₂ h₂) (𝟙 L) b₂ χ₂),
      (∀ {M} (τ : M ⟶ L) (hτ₁ : χ₁.holds τ) (hτ₂ : χ₂.holds τ),
        HEq (p₁.val τ hτ₁).val (p₂.val τ hτ₂).val ∧ HEq (p₁.val τ hτ₁).path (p₂.val τ hτ₂).path) →
      HEq (D.eextend g₁ h₁ b₁ χ₁ p₁).val (D.eextend g₂ h₂ b₂ χ₂ p₂).val ∧
      HEq (D.eextend g₁ h₁ b₁ χ₁ p₁).path (D.eextend g₂ h₂ b₂ χ₂ p₂).path := by
    rintro _ _ rfl _ _ _ _ hb _ _ rfl p₁ p₂ hp
    cases eq_of_heq hb
    have : p₁ = p₂ := CubicalEquiv.PartialFiber.ext fun τ hτ => FiberElem.ext (eq_of_heq (hp τ hτ hτ).1) (eq_of_heq (hp τ hτ hτ).2)
    subst this; exact ⟨HEq.rfl, HEq.rfl⟩
  dsimp only [step3Extend, step3PartialFiber]
  refine hext_cong _ _ hσ_eq _ _ _ _ ha₁_nat _ _ hface_eq _ _ fun {M} τ hτ₁ hτ₂ => ?_
  dsimp only [PartialFiber.union]
  have hcond : (Face.subst τ (Face.subst (σ ≫ h) ψ)).1 (fun _ => .mid) =
      (Face.subst τ (Face.subst σ (Face.subst h ψ))).1 (fun _ => .mid) := by
    rw [face_subst_comp σ h ψ]
  by_cases hc : (Face.subst τ (Face.subst (σ ≫ h) ψ)).1 (fun _ => .mid) = true
  · have hc' : (Face.subst τ (Face.subst σ (Face.subst h ψ))).1 (fun _ => .mid) = true := hcond ▸ hc
    simp only [hc, hc', ↓reduceDIte]
    dsimp only [Tube.at1, Tube.pull]
    have hcomm : (τ ≫ σ ≫ h) ≫ CubeCat.face1 J = (τ ≫ σ ≫ CubeCat.face1 K) ≫ cubeLift h := by
      rw [Category.assoc, Category.assoc, ← face1_cubeLift]; rfl
    constructor
    · have h2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
            (hφ₁ : φ.holds (ρ₁ ≫ g)) (hφ₂ : φ.holds (ρ₂ ≫ g)),
          HEq ((u.val ρ₁ h₁).face (𝟙 M) hφ₁) ((u.val ρ₂ h₂).face (𝟙 M) hφ₂) := by
        rintro _ _ rfl _ _ _ _; rfl
      exact h2 _ _ hcomm _ _ _ _
    · have h2 : ∀ (ρ₁ ρ₂ : M ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
          HEq (B.fam.restr (CubeCat.wk M) (ρ₁ ≫ g) (u.val ρ₁ h₁).base)
            (B.fam.restr (CubeCat.wk M) (ρ₂ ≫ g) (u.val ρ₂ h₂).base) := by
        rintro _ _ rfl _ _; rfl
      exact h2 _ _ hcomm _ _
  · have hc' : ¬ (Face.subst τ (Face.subst σ (Face.subst h ψ))).1 (fun _ => .mid) = true := fun h' => hc (hcond.symm ▸ h')
    simp only [hc, hc']
    -- Compare `step2T1` and `step2Omega` for `(g, ψ, u, a₀)` at `τ ≫ σ ≫ h` vs `(cubeLift h ≫ g, h*ψ, u.pull h, a₀')` at `τ ≫ σ`!
    -- Both `step2TFill`s are identical by `D.tcomp` congruence!
    have hfill_eq : ∀ (hφ₁ : φ.holds (cubeLift (τ ≫ σ ≫ h) ≫ g))
        (hφ₂ : φ.holds (cubeLift (τ ≫ σ) ≫ cubeLift h ≫ g)),
        HEq (step2TFill D g ψ u a₀ hagree (τ ≫ σ ≫ h) hφ₁)
            (step2TFill D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h) a₀' hagree' (τ ≫ σ) hφ₂) := by
      intro hφ₁ hφ₂
      dsimp only [step2TFill]
      have hhl : cubeLift (τ ≫ σ ≫ h) ≫ g = cubeLift (τ ≫ σ) ≫ cubeLift h ≫ g := by
        rw [← Category.assoc (f := τ), cubeLift_comp, Category.assoc]
      have hcong : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ I), g₁ = g₂ →
          ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (ψ₁ ψ₂ : Face M.dim), ψ₁ = ψ₂ →
          ∀ (t₁ : Tube (D.toHSFam g₁ h₁) (𝟙 _) ψ₁) (t₂ : Tube (D.toHSFam g₂ h₂) (𝟙 _) ψ₂), HEq t₁ t₂ →
          ∀ (b₁ : (D.toHSFam g₁ h₁).fiber (CubeCat.face0 M ≫ 𝟙 _))
            (b₂ : (D.toHSFam g₂ h₂).fiber (CubeCat.face0 M ≫ 𝟙 _)), HEq b₁ b₂ →
          ∀ ha₁ ha₂, HEq ((D.tcomp g₁ h₁).fill (𝟙 _) ψ₁ t₁ b₁ ha₁) ((D.tcomp g₂ h₂).fill (𝟙 _) ψ₂ t₂ b₂ ha₂) := by
        rintro _ _ rfl _ _ _ _ rfl _ _ ht _ _ hb _ _
        cases eq_of_heq ht; cases eq_of_heq hb; rfl
      refine hcong _ _ hhl hφ₁ hφ₂ _ _ (by rw [face_subst_comp (τ ≫ σ) h ψ, Category.assoc]) _ _ ?_ _ _ ?_ _ _
      · have htube : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ I), g₁ = g₂ →
            ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (ψ₁ ψ₂ : Face M.dim), ψ₁ = ψ₂ →
            ∀ (t₁ : Tube (D.toHSFam g₁ h₁) (𝟙 _) ψ₁) (t₂ : Tube (D.toHSFam g₂ h₂) (𝟙 _) ψ₂),
            (∀ {N} (ρ : N ⟶ CubeCat.prod M CubeCat.one)
              (hρ₁ : (Face.subst (CubeCat.wk M) ψ₁).holds ρ)
              (hρ₂ : (Face.subst (CubeCat.wk M) ψ₂).holds ρ), HEq (t₁.val ρ hρ₁) (t₂.val ρ hρ₂)) →
            HEq t₁ t₂ := by
          rintro _ _ rfl _ _ _ _ rfl t₁ t₂ hv
          exact heq_of_eq (PartialElem.ext fun ρ hρ => eq_of_heq (hv ρ hρ hρ))
        refine htube _ _ hhl hφ₁ hφ₂ _ _ (by rw [face_subst_comp (τ ≫ σ) h ψ, Category.assoc]) _ _ fun {N} ρ hρ₁ hρ₂ => ?_
        dsimp only [step2TTube, Tube.pull]
        have hcomm : ρ ≫ cubeLift (τ ≫ σ ≫ h) = (ρ ≫ cubeLift (τ ≫ σ)) ≫ cubeLift h := by
          rw [Category.assoc, ← cubeLift_comp, Category.assoc]
        have h2 : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
            ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
              (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
              (hφ₁ : φ.holds (ρ₁ ≫ g)) (hφ₂ : φ.holds (ρ₂ ≫ g)),
            HEq ((u.val ρ₁ h₁).face (𝟙 N) hφ₁) ((u.val ρ₂ h₂).face (𝟙 N) hφ₂) := by
          rintro _ _ rfl _ _ _ _; rfl
        exact h2 _ _ hcomm _ _ _ _
      · dsimp only [step2TBase]
        refine (D.tcast_heq _ _).trans ((?_ : HEq _ _).trans (D.tcast_heq _ _).symm)
        have hfg : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
            HEq x₁ x₂ → ∀ (hφ₁ : φ.holds ((τ ≫ σ) ≫ g₁)) (hφ₂ : φ.holds ((τ ≫ σ) ≫ g₂)),
            HEq (x₁.face (τ ≫ σ) hφ₁) (x₂.face (τ ≫ σ) hφ₂) := by
          rintro _ _ rfl _ _ hx _ _; cases eq_of_heq hx; rfl
        exact (hfg _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) a₀' (a₀.restr h _) ha₀' _ _).symm
    constructor
    · dsimp only [step2T1]
      refine (D.tcast_heq _ _).trans ((?_ : HEq _ _).trans (D.tcast_heq _ _).symm)
      have htr : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ I), g₁ = g₂ →
          ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂),
          HEq x₁ x₂ → HEq (D.trestr (CubeCat.face1 M) g₁ h₁ x₁) (D.trestr (CubeCat.face1 M) g₂ h₂ x₂) := by
        rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
      exact htr _ _ (by rw [← Category.assoc (f := τ), cubeLift_comp, Category.assoc]) _ _ _ _ (hfill_eq _ _)
    · dsimp only [step2Omega]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hbox : cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ ≫ h) ≫ g =
          cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ) ≫ cubeLift h ≫ g := by
        rw [← Category.assoc (f := τ), cubeLift_comp, Category.assoc]
      have hface_box : Face.or (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
          (Face.subst (CubeCat.wk M) (Face.subst (τ ≫ σ ≫ h) ψ)) =
          Face.or (Face.or (Face.eq0 (CubeCat.snd M CubeCat.one 0)) (Face.eq1 (CubeCat.snd M CubeCat.one 0)))
          (Face.subst (CubeCat.wk M) (Face.subst (τ ≫ σ) (Face.subst h ψ))) := by
        rw [face_subst_comp (τ ≫ σ) h ψ, Category.assoc]
      have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ I), g₁ = g₂ →
          ∀ (φ₁ φ₂ : Face (CubeCat.prod M CubeCat.one).dim), φ₁ = φ₂ →
          ∀ (t₁ : Tube B.fam g₁ φ₁) (t₂ : Tube B.fam g₂ φ₂), HEq t₁ t₂ →
          ∀ (b₁ : B.fam.fiber (CubeCat.face0 _ ≫ g₁)) (b₂ : B.fam.fiber (CubeCat.face0 _ ≫ g₂)), HEq b₁ b₂ →
          ∀ ha₁ ha₂, HEq (B.comp.comp g₁ φ₁ t₁ b₁ ha₁) (B.comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
        rintro _ _ rfl _ _ rfl _ _ ht _ _ hb _ _
        cases eq_of_heq ht; cases eq_of_heq hb; rfl
      refine hcomp_cong _ _ hbox _ _ hface_box _ _ ?_ _ _ ?_ _ _
      · have htube : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one ⟶ I), g₁ = g₂ →
            ∀ (φ₁ φ₂ : Face (CubeCat.prod M CubeCat.one).dim), φ₁ = φ₂ →
            ∀ (t₁ : Tube B.fam g₁ φ₁) (t₂ : Tube B.fam g₂ φ₂),
            (∀ {N} (ρ : N ⟶ CubeCat.prod (CubeCat.prod M CubeCat.one) CubeCat.one)
              (hρ₁ : (Face.subst (CubeCat.wk _) φ₁).holds ρ)
              (hρ₂ : (Face.subst (CubeCat.wk _) φ₂).holds ρ), HEq (t₁.val ρ hρ₁) (t₂.val ρ hρ₂)) →
            HEq t₁ t₂ := by
          rintro _ _ rfl _ _ rfl t₁ t₂ hv
          exact heq_of_eq (PartialElem.ext fun ρ hρ => eq_of_heq (hv ρ hρ hρ))
        refine htube _ _ hbox _ _ hface_box _ _ fun {N} ρ hρ₁ hρ₂ => ?_
        change (Face.or (Face.or (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))
            (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd M CubeCat.one 0))))
          (Face.subst (CubeCat.wk _) (Face.subst (CubeCat.wk M) (Face.subst (τ ≫ σ) (Face.subst h ψ))))).holds ρ at hρ₂
        rcases (Face.holds_or_iff _ _ ρ).mp hρ₂ with h01 | hψ2
        · dsimp only [PartialElem.union]
          simp only [(Face.eq_top_iff_mid _).mp h01, ↓reduceDIte]
          rcases (Face.holds_or_iff _ _ ρ).mp h01 with h0 | h1'
          · simp only [(Face.eq_top_iff_mid _).mp h0, ↓reduceDIte]
            dsimp only [PartialElem.ofTotal]
            rw [← B.fam.restr_comp, ← B.fam.restr_comp]
            have heq : ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ I), g₁ = g₂ →
                ∀ (h₁ : φ.holds g₁) (h₂ : φ.holds g₂) (x₁ : D.tfiber g₁ h₁) (x₂ : D.tfiber g₂ h₂),
                HEq x₁ x₂ →
                HEq (B.fam.restr (ρ ≫ cubeLift (CubeCat.wk M)) g₁ (D.emap g₁ h₁ x₁))
                  (B.fam.restr (ρ ≫ cubeLift (CubeCat.wk M)) g₂ (D.emap g₂ h₂ x₂)) := by
              rintro _ _ rfl _ _ _ _ hx; cases eq_of_heq hx; rfl
            exact heq _ _ (by rw [← Category.assoc (f := τ), cubeLift_comp, Category.assoc]) _ _ _ _ (hfill_eq _ _)
          · have h0_false : ¬ (Face.subst ρ (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd M CubeCat.one 0)))).1 (fun _ => .mid) = true := by
              intro h0
              have h0' := (Face.holds_subst_iff _ _ ρ).mp ((Face.eq_top_iff_mid _).mpr h0)
              have h1'' := (Face.holds_subst_iff _ _ ρ).mp h1'
              rw [Face.holds, Face.eq_top_iff_mid] at h0' h1''
              dsimp only [Face.subst, Face.eq0, Face.eq1] at h0' h1''
              simp only [decide_eq_true_eq] at h0' h1''
              rw [h0'] at h1''; cases h1''
            simp only [h0_false]
            dsimp only [PartialElem.ofTotal]
            change HEq (B.fam.restr _ ((cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ ≫ h)) ≫ g) _)
              (B.fam.restr _ ((cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ)) ≫ cubeLift h ≫ g) _)
            rw [← B.fam.restr_comp, ← B.fam.restr_comp]
            have hcomm : ρ ≫ cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ ≫ h) =
                (ρ ≫ cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ)) ≫ cubeLift h := by
              rw [← Category.assoc (f := τ), cubeLift_comp]; rfl
            refine (B.fam.restr_heq_of_eq hcomm g _).trans ?_
            rw [B.fam.restr_comp, B.comp.fill_natural h g ψ (unglueTube D g ψ u) a₀.base hagree_B]
            have hb0 : cast (congrArg B.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_cubeLift, Category.assoc])))
                (B.fam.restr h (CubeCat.face0 J ≫ g) a₀.base) = a₀'.base := by
              refine eq_of_heq ((cast_heq _ _).trans ?_)
              have hgb : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
                  HEq x₁ x₂ → HEq x₁.base x₂.base := by rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              exact (hgb _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) a₀' (a₀.restr h _) ha₀').symm
            have hfc : ∀ (b₁ b₂ : B.fam.fiber (CubeCat.face0 K ≫ cubeLift h ≫ g)), b₁ = b₂ →
                ∀ ha₁ ha₂, B.comp.fill (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₁ ha₁ =
                  B.comp.fill (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₂ ha₂ := by
              rintro _ _ rfl _ _; rfl
            exact heq_of_eq (congrArg (B.fam.restr (ρ ≫ cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ)) (cubeLift h ≫ g)) (hfc _ _ hb0 _ _))
        · have hψ1 : (Face.subst (CubeCat.wk _) (Face.subst (CubeCat.wk M) (Face.subst (τ ≫ σ ≫ h) ψ))).holds ρ := by
            rw [face_subst_comp (τ ≫ σ) h ψ, Category.assoc] at hψ2; exact hψ2
          rw [PartialElem.union_right _ _ _ _ hψ1, PartialElem.union_right _ _ _ _ hψ2]
          dsimp only [Tube.pull]
          have hcomm : ρ ≫ cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ ≫ h) =
              (ρ ≫ cubeLift (CubeCat.wk M) ≫ cubeLift (τ ≫ σ)) ≫ cubeLift h := by
            rw [← Category.assoc (f := τ), cubeLift_comp]; rfl
          have h2 : ∀ (ρ₁ ρ₂ : N ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
              ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
                (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
              HEq (u.val ρ₁ h₁).base (u.val ρ₂ h₂).base := by rintro _ _ rfl _ _; rfl
          exact h2 _ _ hcomm _ _
      · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hgb : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
            HEq x₁ x₂ → HEq (B.fam.restr (CubeCat.wk M ≫ τ ≫ σ) g₁ x₁.base) (B.fam.restr (CubeCat.wk M ≫ τ ≫ σ) g₂ x₂.base) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        have h1 := (hgb _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) a₀' (a₀.restr h _) ha₀').symm
        dsimp only [GlueElem.restr] at h1
        rw [← B.fam.restr_comp] at h1
        exact (B.fam.restr_heq_of_eq (by simp only [Category.assoc]) (CubeCat.face0 J ≫ g) a₀.base).trans h1

/-- Step 4 naturality: `step4B1` commutes with pulling back the box along `h : K ⟶ J`! -/
private theorem step4B1_natural {K J : CubeCat} (h : K ⟶ J)
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ)
    (a₀' : GlueElem D (CubeCat.face0 K ≫ cubeLift h ≫ g))
    (ha₀' : HEq a₀' (a₀.restr h (CubeCat.face0 J ≫ g)))
    (hagree' : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst h ψ).holds τ),
      a₀'.restr τ (CubeCat.face0 K ≫ cubeLift h ≫ g) = (u.pull h).at0.val τ hτ) :
    HEq (B.fam.restr h (CubeCat.face1 J ≫ g) (step4B1 D g ψ u a₀ hagree))
        (step4B1 D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h) a₀' hagree') := by
  dsimp only [step4B1]
  have hcast : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g = g')
      (x : B.fam.fiber (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g)),
      HEq (B.fam.restr h g' (cast (congrArg B.fam.fiber hg') x))
        (B.fam.restr h (CubeCat.face1 J ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g) x) := by
    rintro _ rfl _; rfl
  refine (hcast _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
  refine (B.comp.comp_natural h _ _ _ _ _).trans ?_
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have h1 : CubeCat.face1 K ≫ cubeLift h ≫ g = h ≫ CubeCat.face1 J ≫ g := by
    rw [← Category.assoc, face1_cubeLift, Category.assoc]
  have hline : cubeLift h ≫ CubeCat.wk J ≫ CubeCat.face1 J ≫ g =
      CubeCat.wk K ≫ CubeCat.face1 K ≫ cubeLift h ≫ g := by
    rw [← Category.assoc, cubeLift_wk, Category.assoc, h1]
  have hface : Face.subst h (Face.or (Face.subst (CubeCat.face1 J ≫ g) φ) ψ) =
      Face.or (Face.subst (CubeCat.face1 K ≫ cubeLift h ≫ g) φ) (Face.subst h ψ) := by
    have hsor : ∀ {M N : CubeCat} (f : M ⟶ N) (a b : Face N.dim),
        Face.subst f (Face.or a b) = Face.or (Face.subst f a) (Face.subst f b) := fun _ _ _ => rfl
    rw [hsor, face_subst_comp h (CubeCat.face1 J ≫ g) φ, h1]
  have hcomp_cong : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I), g₁ = g₂ →
      ∀ (χ₁ χ₂ : Face K.dim), χ₁ = χ₂ →
      ∀ (t₁ : Tube B.fam g₁ χ₁) (t₂ : Tube B.fam g₂ χ₂), HEq t₁ t₂ →
      ∀ (b₁ : B.fam.fiber (CubeCat.face0 K ≫ g₁)) (b₂ : B.fam.fiber (CubeCat.face0 K ≫ g₂)), HEq b₁ b₂ →
      ∀ ha₁ ha₂, HEq (B.comp.comp g₁ χ₁ t₁ b₁ ha₁) (B.comp.comp g₂ χ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl _ _ ht _ _ hb _ _
    cases eq_of_heq ht; cases eq_of_heq hb; rfl
  have hagree_B : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      B.fam.restr τ (CubeCat.face0 J ≫ g) a₀.base = (unglueTube D g ψ u).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree τ hτ)
  have hagree_B' : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst h ψ).holds τ),
      B.fam.restr τ (CubeCat.face0 K ≫ cubeLift h ≫ g) a₀'.base = (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)).at0.val τ hτ :=
    fun τ hτ => congrArg GlueElem.base (hagree' τ hτ)
  have ha₁_eq : HEq (B.fam.restr h (CubeCat.face1 J ≫ g) (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B))
      (B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) a₀'.base hagree_B') := by
    have hbn := B.comp.comp_natural h g ψ (unglueTube D g ψ u) a₀.base hagree_B
    have hb0 : cast (congrArg B.fam.fiber (Eq.symm (by rw [← Category.assoc, face0_cubeLift, Category.assoc])))
        (B.fam.restr h (CubeCat.face0 J ≫ g) a₀.base) = a₀'.base := by
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      have hgb : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
          HEq x₁ x₂ → HEq x₁.base x₂.base := by rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact (hgb _ _ (by rw [← Category.assoc, face0_cubeLift, Category.assoc]) a₀' (a₀.restr h _) ha₀').symm
    have hcong_B : ∀ (b₁ b₂ : B.fam.fiber (CubeCat.face0 K ≫ cubeLift h ≫ g)), b₁ = b₂ →
        ∀ ha₁ ha₂, B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₁ ha₁ =
          B.comp.comp (cubeLift h ≫ g) (Face.subst h ψ) (unglueTube D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h)) b₂ ha₂ := by
      rintro _ _ rfl _ _; rfl
    exact hbn.trans (heq_of_eq (hcong_B _ _ hb0 _ _))
  refine hcomp_cong _ _ hline _ _ hface _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I), g₁ = g₂ →
        ∀ (χ₁ χ₂ : Face K.dim), χ₁ = χ₂ →
        ∀ (t₁ : Tube B.fam g₁ χ₁) (t₂ : Tube B.fam g₂ χ₂),
        (∀ {M} (τ : M ⟶ CubeCat.prod K CubeCat.one)
          (hτ₁ : (Face.subst (CubeCat.wk K) χ₁).holds τ)
          (hτ₂ : (Face.subst (CubeCat.wk K) χ₂).holds τ), HEq (t₁.val τ hτ₁) (t₂.val τ hτ₂)) →
        HEq t₁ t₂ := by
      rintro _ _ rfl _ _ rfl t₁ t₂ hv
      exact heq_of_eq (PartialElem.ext fun τ hτ => eq_of_heq (hv τ hτ hτ))
    refine htube _ _ hline _ _ hface _ _ fun {M} τ hτ₁ hτ₂ => ?_
    dsimp only [Tube.pull, PartialElem.union]
    have hcond : (Face.subst (τ ≫ cubeLift h) (Face.subst (CubeCat.wk J) (Face.subst (CubeCat.face1 J ≫ g) φ))).1 (fun _ => .mid) =
        (Face.subst τ (Face.subst (CubeCat.wk K) (Face.subst (CubeCat.face1 K ≫ cubeLift h ≫ g) φ))).1 (fun _ => .mid) := by
      rw [face_subst_comp (τ ≫ cubeLift h), face_subst_comp τ, Category.assoc, cubeLift_wk,
        face_subst_comp (τ ≫ CubeCat.wk K ≫ h), face_subst_comp (τ ≫ CubeCat.wk K)]
      exact congrFun (congrArg Subtype.val (congrArg (fun (t : M ⟶ I) => Face.subst t φ)
        (by rw [Category.assoc, Category.assoc, ← h1]; rfl))) _
    by_cases hc : (Face.subst (τ ≫ cubeLift h) (Face.subst (CubeCat.wk J) (Face.subst (CubeCat.face1 J ≫ g) φ))).1 (fun _ => .mid) = true
    · have hc' : (Face.subst τ (Face.subst (CubeCat.wk K) (Face.subst (CubeCat.face1 K ≫ cubeLift h ≫ g) φ))).1 (fun _ => .mid) = true :=
        hcond ▸ hc
      simp only [hc, hc', ↓reduceDIte]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hwk : (τ ≫ cubeLift h) ≫ CubeCat.wk J = (τ ≫ CubeCat.wk K) ≫ h := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      have hsnd : (τ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev =
          τ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev := by
        rw [Category.assoc, ← Category.assoc (f := cubeLift h)]
        have hL : cubeLift h ≫ CubeCat.snd J CubeCat.one = CubeCat.snd K CubeCat.one := CubeCat.pair_snd ..
        rw [hL]
      have hsec_eq : CubeCat.pair (𝟙 M) ((τ ≫ cubeLift h) ≫ CubeCat.snd J CubeCat.one ≫ CubeCat.rev) =
          CubeCat.pair (𝟙 M) (τ ≫ CubeCat.snd K CubeCat.one ≫ CubeCat.rev) := by rw [hsnd]
      have h2 : ∀ (ρ₁ ρ₂ : M ⟶ J), ρ₁ = ρ₂ →
          ∀ (h₁ : φ.holds (ρ₁ ≫ CubeCat.face1 J ≫ g)) (h₂ : φ.holds (ρ₂ ≫ CubeCat.face1 J ≫ g)),
          HEq (step3Extend D g ψ u a₀ hagree ρ₁ h₁).path (step3Extend D g ψ u a₀ hagree ρ₂ h₂).path := by
        rintro _ _ rfl _ _; rfl
      have hφ_rhs : φ.holds ((τ ≫ CubeCat.wk K) ≫ CubeCat.face1 K ≫ cubeLift h ≫ g) :=
        (Face.holds_subst_iff φ _ (τ ≫ CubeCat.wk K)).mp
          ((Face.holds_subst_iff _ (CubeCat.wk K) τ).mp ((Face.eq_top_iff_mid _).mpr hc'))
      have hφ_lhs : φ.holds (((τ ≫ cubeLift h) ≫ CubeCat.wk J) ≫ CubeCat.face1 J ≫ g) := by
        rw [hwk, Category.assoc, ← h1]; exact hφ_rhs
      have hp_eq : HEq (step3Extend D g ψ u a₀ hagree ((τ ≫ cubeLift h) ≫ CubeCat.wk J) hφ_lhs).path
          (step3Extend D (cubeLift h ≫ g) (Face.subst h ψ) (u.pull h) a₀' hagree' (τ ≫ CubeCat.wk K) hφ_rhs).path :=
        (h2 _ _ hwk hφ_lhs (by rw [Category.assoc, ← h1]; exact hφ_rhs)).trans
          (step3Extend_box_natural D h g ψ u a₀ hagree a₀' ha₀' hagree' (τ ≫ CubeCat.wk K) hφ_rhs).2
      have hrc : ∀ (s₁ s₂ : M ⟶ CubeCat.prod M CubeCat.one), s₁ = s₂ →
          ∀ (g₁ g₂ : CubeCat.prod M CubeCat.one ⟶ I), g₁ = g₂ →
          ∀ (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂), HEq x₁ x₂ →
          HEq (B.fam.restr s₁ g₁ x₁) (B.fam.restr s₂ g₂ x₂) := by
        rintro _ _ rfl _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hrc _ _ hsec_eq _ _ (by rw [hwk, Category.assoc, ← h1]) _ _ hp_eq
    · have hc' : ¬ (Face.subst τ (Face.subst (CubeCat.wk K) (Face.subst (CubeCat.face1 K ≫ cubeLift h ≫ g) φ))).1 (fun _ => .mid) = true :=
        fun h' => hc (hcond.symm ▸ h')
      simp only [hc, hc']
      dsimp only [PartialElem.ofTotal]
      rw [← B.fam.restr_comp, ← B.fam.restr_comp]
      have hcomm : (τ ≫ cubeLift h) ≫ CubeCat.wk J = (τ ≫ CubeCat.wk K) ≫ h := by
        rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      refine (B.fam.restr_heq_of_eq hcomm _ _).trans ?_
      rw [B.fam.restr_comp]
      have hrc : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
          HEq x₁ x₂ → HEq (B.fam.restr (τ ≫ CubeCat.wk K) g₁ x₁) (B.fam.restr (τ ≫ CubeCat.wk K) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hrc _ _ h1.symm _ _ ha₁_eq
  · refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    have hcast0 : ∀ (g' : J ⟶ I) (hg' : CubeCat.face1 J ≫ g = g'),
        HEq (B.fam.restr h g' (cast (congrArg B.fam.fiber hg')
            (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B)))
          (B.fam.restr h (CubeCat.face1 J ≫ g)
            (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base hagree_B)) := by
      rintro _ rfl; rfl
    exact (hcast0 _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp])).trans ha₁_eq

/-- Step 5: the full CCHM Kan composition structure on `pshGlueFam D`! -/
public def pshGlueFam_comp : CompStruct (pshGlueFam D) where
  comp {J} g ψ u a₀ hagree :=
    { base := step4B1 D g ψ u a₀ hagree
      face := fun σ hσ => (step3Extend D g ψ u a₀ hagree σ hσ).val
      face_nat := fun τ σ hσ => (step3Extend_natural D τ g ψ u a₀ hagree σ hσ).1
      coh := fun σ hσ => step4B1_coh D g ψ u a₀ hagree σ hσ }
  comp_face {J} g ψ u a₀ hagree {K} σ hσ := by
    apply GlueElem.ext
    · exact step4B1_psi D g ψ u a₀ hagree σ hσ
    · intro L τ hτ
      have hψ_τσ : ψ.holds (τ ≫ σ) := Face.holds_comp τ hσ
      exact (step3Extend_psi D g ψ u a₀ hagree (τ ≫ σ) hτ hψ_τσ).1.trans
        (congrArg (fun x => x.face (𝟙 L) hτ) (u.at1.nat τ σ hσ).symm)
  comp_natural {K J} h g ψ u a₀ hagree := by
    have h1 : CubeCat.face1 K ≫ cubeLift h ≫ g = h ≫ CubeCat.face1 J ≫ g := by
      rw [← Category.assoc, face1_cubeLift, Category.assoc]
    have hg_ext : ∀ (g₁ g₂ : K ⟶ I), g₁ = g₂ → ∀ (x₁ : GlueElem D g₁) (x₂ : GlueElem D g₂),
        HEq x₁.base x₂.base →
        (∀ {L} (σ : L ⟶ K) (h₁ : φ.holds (σ ≫ g₁)) (h₂ : φ.holds (σ ≫ g₂)),
          HEq (x₁.face σ h₁) (x₂.face σ h₂)) →
        HEq x₁ x₂ := by
      rintro _ _ rfl _ _ hb hf
      exact heq_of_eq (GlueElem.ext (eq_of_heq hb) fun σ hσ => eq_of_heq (hf σ hσ hσ))
    have hagree' : ∀ {L : CubeCat} (τ : L ⟶ K) (hτ : (Face.subst h ψ).holds τ),
        (cast (congrArg (pshGlueFam D).fiber (Eq.symm (by rw [← Category.assoc, face0_cubeLift, Category.assoc])))
          (a₀.restr h (CubeCat.face0 J ≫ g))).restr τ (CubeCat.face0 K ≫ cubeLift h ≫ g) =
          (u.pull h).at0.val τ hτ := fun {L} τ hτ => by
      have hcast : ∀ (g' : K ⟶ I) (hg' : h ≫ CubeCat.face0 J ≫ g = g'),
          HEq ((pshGlueFam D).restr τ g' (cast (congrArg (pshGlueFam D).fiber hg') (a₀.restr h (CubeCat.face0 J ≫ g))))
            ((pshGlueFam D).restr τ (h ≫ CubeCat.face0 J ≫ g) (a₀.restr h (CubeCat.face0 J ≫ g))) := by
        rintro _ rfl; rfl
      refine eq_of_heq ((hcast _ (Eq.symm (by rw [← Category.assoc, face0_cubeLift, Category.assoc]))).trans ?_)
      change HEq ((pshGlueFam D).restr τ (h ≫ CubeCat.face0 J ≫ g)
        ((pshGlueFam D).restr h (CubeCat.face0 J ≫ g) a₀)) _
      rw [← (pshGlueFam D).restr_comp, hagree (τ ≫ h) ((Face.holds_subst_iff ψ h τ).mp hτ)]
      dsimp only [Tube.at0, Tube.pull]
      have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
          ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁)
            (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂),
          HEq (u.val ρ₁ h₁) (u.val ρ₂ h₂) := by rintro _ _ rfl _ _; rfl
      exact h2 _ _ (by rw [Category.assoc, ← face0_cubeLift]; rfl) _ _
    refine hg_ext _ _ h1.symm _ _ ?_ ?_
    · exact step4B1_natural D h g ψ u a₀ hagree _ (cast_heq _ _) hagree'
    · intro L σ hσ₁ hσ₂
      exact (step3Extend_box_natural D h g ψ u a₀ hagree _ (cast_heq _ _) hagree' σ hσ₂).1

/-- For any discrete base family `B = FibFam.ofDiscrete Y I`, the base of `Glue` Kan composition
    reduces definitionally (`rfl`) to `a₀.base`. -/
public theorem pshGlueFam_comp_base_ofDiscrete {I : CubeCat} {Y : Type u} {φ : Face I.dim}
    (D : GlueData (FibFam.ofDiscrete Y I) φ) {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ) :
    ((pshGlueFam_comp D).comp g ψ u a₀ hagree).base = a₀.base := by
  rfl

/-- When `φ` holds at the target endpoint `face1 J ≫ g`, there is a canonical cubical path in `B`
    connecting `((pshGlueFam_comp D).coe g a₀).base` (at `0`) to `B.comp.coe g a₀.base` (at `1`). -/
public def pshGlueFam_coe_base_path {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (h₁ : φ.holds (CubeCat.face1 J ≫ g)) :
    B.fam.fiber (CubeCat.wk J ≫ CubeCat.face1 J ≫ g) :=
  (step3Extend D g Face.bot (PartialElem.bot (pshGlueFam D) g) a₀
    (fun _ h => False.elim (Face.not_holds_bot h)) (𝟙 J) h₁).path

public theorem pshGlueFam_coe_base_path_face0 {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (h₁ : φ.holds (CubeCat.face1 J ≫ g)) :
    HEq (B.fam.restr (CubeCat.face0 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g)
      (pshGlueFam_coe_base_path D g a₀ h₁))
      ((pshGlueFam_comp D).coe g a₀).base := by
  have hp0 := (step3Extend D g Face.bot (PartialElem.bot (pshGlueFam D) g) a₀
    (fun _ h => False.elim (Face.not_holds_bot h)) (𝟙 J) h₁).path0
  have hcoh := ((pshGlueFam_comp D).coe g a₀).coh (𝟙 J) h₁
  exact hp0.trans (heq_of_eq (hcoh.trans (B.fam.restr_id (CubeCat.face1 J ≫ g) _)))

public theorem pshGlueFam_coe_base_path_face1 {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (h₁ : φ.holds (CubeCat.face1 J ≫ g)) :
    HEq (B.fam.restr (CubeCat.face1 J) (CubeCat.wk J ≫ CubeCat.face1 J ≫ g)
      (pshGlueFam_coe_base_path D g a₀ h₁))
      (B.comp.coe g a₀.base) := by
  have hp1 := (step3Extend D g Face.bot (PartialElem.bot (pshGlueFam D) g) a₀
    (fun _ h => False.elim (Face.not_holds_bot h)) (𝟙 J) h₁).path1
  refine hp1.trans (heq_of_eq ?_)
  have hid := B.fam.restr_id (CubeCat.face1 J ≫ g)
    (B.comp.comp g Face.bot (unglueTube D g Face.bot (PartialElem.bot (pshGlueFam D) g)) a₀.base
      (fun _ h => False.elim (Face.not_holds_bot h)))
  refine hid.trans ?_
  dsimp only [CompStruct.coe]
  congr 1
  exact PartialElem.ext fun _ h => False.elim (Face.not_holds_bot h)

/-- When `φ` holds along the entire line `g : J × 1 ⟶ I`, the `face` component of
    `pshGlueFam_comp D` at `𝟙 J` reduces strictly to `D.tcomp g hφ`! -/
public theorem pshGlueFam_comp_face_of_holds {J : CubeCat}
    (g : CubeCat.prod J CubeCat.one ⟶ I) (hφ : φ.holds g) (ψ : Face J.dim)
    (u : Tube (pshGlueFam D) g ψ) (a₀ : GlueElem D (CubeCat.face0 J ≫ g))
    (hagree : ∀ {L : CubeCat} (τ : L ⟶ J) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 J ≫ g) = u.at0.val τ hτ) :
    ((pshGlueFam_comp D).comp g ψ u a₀ hagree).face (𝟙 J)
      (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face1 J) hφ) =
    (D.tcomp g hφ).comp (𝟙 (CubeCat.prod J CubeCat.one)) ψ
      { val := fun {L} τ hτ => (u.val τ hτ).face (𝟙 L) (by rw [Category.id_comp]; exact Face.holds_comp τ hφ)
        nat := fun {M L} h τ hτ => by
          have hn := u.nat h τ hτ
          have h1 := congrArg (fun x : GlueElem D _ => x.face (𝟙 M) (by rw [Category.id_comp]; exact Face.holds_comp (h ≫ τ) hφ)) hn
          dsimp only [pshGlueFam, GlueElem.restr] at h1
          have h2 : (u.val τ hτ).face (𝟙 M ≫ h) (by rw [Category.id_comp]; exact Face.holds_comp (h ≫ τ) hφ) =
              D.trestr h (τ ≫ g) (Face.holds_comp τ hφ) ((u.val τ hτ).face (𝟙 L) (by rw [Category.id_comp]; exact Face.holds_comp τ hφ)) := by
            have hfn := (u.val τ hτ).face_nat h (𝟙 L) (by rw [Category.id_comp]; exact Face.holds_comp τ hφ)
            exact hfn.symm
          exact h2.symm.trans h1 }
      (a₀.face (𝟙 J) (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face0 J) hφ))
      (fun {L} τ hτ => by
        have ha := hagree τ hτ
        have h1 := congrArg (fun x : GlueElem D _ => x.face (𝟙 L) (by rw [Category.id_comp]; exact Face.holds_comp (τ ≫ CubeCat.face0 J) hφ)) ha
        dsimp only [GlueElem.restr] at h1
        have h2 : a₀.face (𝟙 L ≫ τ) (by rw [Category.id_comp]; exact Face.holds_comp (τ ≫ CubeCat.face0 J) hφ) =
            D.trestr τ (CubeCat.face0 J ≫ g) (Face.holds_comp (CubeCat.face0 J) hφ)
              (a₀.face (𝟙 J) (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face0 J) hφ)) :=
          (a₀.face_nat τ (𝟙 J) (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face0 J) hφ)).symm
        exact h2.symm.trans h1) := by
  dsimp only [pshGlueFam_comp, step3Extend]
  have hφ_lift : φ.holds (cubeLift (𝟙 J) ≫ g) := by rw [cubeLift_id, Category.id_comp]; exact hφ
  have hδ1 : (Face.subst (𝟙 J) (Face.forallOne (Face.subst g φ))).holds (𝟙 J) := by
    rw [Face.holds_subst_iff, Category.id_comp, Face.holds_forallOne_iff, Face.holds_subst_iff]
    exact hφ_lift
  have hor1 : (Face.or (Face.subst (𝟙 J) ψ) (Face.subst (𝟙 J) (Face.forallOne (Face.subst g φ)))).holds (𝟙 J) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inr hδ1)
  have hef := D.eextend_face (𝟙 J ≫ CubeCat.face1 J ≫ g)
    (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face1 J) hφ)
    (B.fam.restr (𝟙 J) (CubeCat.face1 J ≫ g)
      (B.comp.comp g ψ (unglueTube D g ψ u) a₀.base
        (fun τ hτ => congrArg GlueElem.base (hagree τ hτ))))
    (Face.or (Face.subst (𝟙 J) ψ) (Face.subst (𝟙 J) (Face.forallOne (Face.subst g φ))))
    (step3PartialFiber D g ψ u a₀ hagree (𝟙 J) (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face1 J) hφ))
    (𝟙 J) hor1
  have hv := congrArg FiberElem.val hef
  dsimp only [FiberElem.restr, GlueData.toHSFam] at hv
  rw [D.trestr_id] at hv
  rw [hv]
  have hpf_eq : ((step3PartialFiber D g ψ u a₀ hagree (𝟙 J)
      (by rw [Category.id_comp]; exact Face.holds_comp (CubeCat.face1 J) hφ)).val (𝟙 J) hor1).val =
      step2T1 D g ψ u a₀ hagree (𝟙 J ≫ 𝟙 J) (by rw [Category.id_comp]; exact hφ_lift) := by
    dsimp only [step3PartialFiber, PartialFiber.union]
    split_ifs with hψ1
    · have hψ' : ψ.holds (𝟙 J ≫ 𝟙 J) :=
        (Face.holds_subst_iff ψ (𝟙 J) (𝟙 J)).mp ((Face.eq_top_iff_mid _).mpr hψ1)
      exact (step2T1_psi D g ψ u a₀ hagree (𝟙 J ≫ 𝟙 J) (by rw [Category.id_comp]; exact hφ_lift) hψ').symm
    · rfl
  rw [hpf_eq]
  dsimp only [step2T1, step2TFill]
  have hfill1 := (D.tcomp (cubeLift (𝟙 J ≫ 𝟙 J) ≫ g) (by rw [Category.id_comp]; exact hφ_lift)).fill_face1
    (𝟙 (CubeCat.prod J CubeCat.one)) (Face.subst (𝟙 J ≫ 𝟙 J) ψ)
    (step2TTube D g ψ u (𝟙 J ≫ 𝟙 J) (by rw [Category.id_comp]; exact hφ_lift))
    (step2TBase D g a₀ (𝟙 J ≫ 𝟙 J) (by rw [Category.id_comp]; exact hφ_lift))
    (step2TAgree D g ψ u a₀ hagree (𝟙 J ≫ 𝟙 J) (by rw [Category.id_comp]; exact hφ_lift))
  have hid_lift : cubeLift (𝟙 J ≫ 𝟙 J) ≫ g = g := by rw [Category.id_comp, cubeLift_id, Category.id_comp]
  have hcomp_id : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : g' = g) (hφ' : φ.holds g')
      (ψ' : Face J.dim) (hψ' : ψ' = ψ)
      (u₁ : Tube (D.toHSFam g' hφ') (𝟙 (CubeCat.prod J CubeCat.one)) ψ')
      (b₁ : (D.toHSFam g' hφ').fiber (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one))) (ha₁ : _)
      (u₂ : Tube (D.toHSFam g hφ) (𝟙 (CubeCat.prod J CubeCat.one)) ψ)
      (b₂ : (D.toHSFam g hφ).fiber (CubeCat.face0 J ≫ 𝟙 (CubeCat.prod J CubeCat.one))) (ha₂ : _),
      (∀ {L} (τ : L ⟶ CubeCat.prod J CubeCat.one) (hτ₁ : (Face.subst (CubeCat.wk J) ψ').holds τ)
        (hτ₂ : (Face.subst (CubeCat.wk J) ψ).holds τ), HEq (u₁.val τ hτ₁) (u₂.val τ hτ₂)) →
      HEq b₁ b₂ →
      HEq ((D.tcomp g' hφ').comp (𝟙 (CubeCat.prod J CubeCat.one)) ψ' u₁ b₁ ha₁)
          ((D.tcomp g hφ).comp (𝟙 (CubeCat.prod J CubeCat.one)) ψ u₂ b₂ ha₂) := by
    rintro _ rfl _ _ rfl u₁ b₁ ha₁ u₂ b₂ ha₂ hu hb
    cases eq_of_heq hb
    have hu_eq : u₁ = u₂ := PartialElem.ext fun τ hτ => eq_of_heq (hu τ hτ hτ)
    subst hu_eq; rfl
  refine eq_of_heq ((GlueData.tcast_heq D _ _).trans ((heq_of_eq hfill1).trans ?_))
  refine hcomp_id (cubeLift (𝟙 J ≫ 𝟙 J) ≫ g) hid_lift (by rw [Category.id_comp]; exact hφ_lift)
    (Face.subst (𝟙 J ≫ 𝟙 J) ψ) (by rw [Category.id_comp]; exact Face.subst_id ψ) _ _ _ _ _ _ ?_ ?_
  · intro L τ hτ₁ hτ₂
    have hτ_eq : τ ≫ cubeLift (𝟙 J ≫ 𝟙 J) = τ := by rw [Category.id_comp, cubeLift_id, Category.comp_id]
    have h2 : ∀ (ρ₁ ρ₂ : L ⟶ CubeCat.prod J CubeCat.one), ρ₁ = ρ₂ →
        ∀ (h₁ : (Face.subst (CubeCat.wk J) ψ).holds ρ₁) (h₂ : (Face.subst (CubeCat.wk J) ψ).holds ρ₂)
          (hf₁ : φ.holds (𝟙 L ≫ ρ₁ ≫ g)) (hf₂ : φ.holds (𝟙 L ≫ ρ₂ ≫ g)),
        HEq ((u.val ρ₁ h₁).face (𝟙 L) hf₁) ((u.val ρ₂ h₂).face (𝟙 L) hf₂) := by
      rintro _ _ rfl _ _ _ _; rfl
    exact h2 _ _ hτ_eq _ _ _ _
  · have hb_eq : ∀ (h₁ : φ.holds (𝟙 J ≫ CubeCat.face0 J ≫ g)) (h₂ : φ.holds (𝟙 J ≫ CubeCat.face0 J ≫ g)),
        HEq (a₀.face (𝟙 J) h₁) (a₀.face (𝟙 J) h₂) := fun _ _ => HEq.rfl
    exact (GlueData.tcast_heq D _ _).trans (hb_eq _ _)

/-- The fibrant CCHM `Glue` family `fibGlueFam D : FibFam.{u} I`! -/
@[expose] public def fibGlueFam : FibFam.{u} I :=
  ⟨pshGlueFam D, pshGlueFam_comp D⟩

/-- Pull back `GlueData B φ` along `f : K ⟶ I`. -/
@[expose] public def GlueData.pull {K : CubeCat} (f : K ⟶ I) :
    GlueData (B.pull f) (Face.subst f φ) where
  tfiber σ hσ := D.tfiber (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
  trestr τ σ hσ x := D.trestr τ (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) x
  trestr_id σ hσ x := D.trestr_id (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) x
  trestr_comp τ₁ τ₂ σ hσ x := D.trestr_comp τ₁ τ₂ (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) x
  tcomp σ hσ := D.tcomp (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
  tcomp_natural τ σ hσ := D.tcomp_natural τ (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ)
  emap σ hσ x := D.emap (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) x
  emap_restr τ σ hσ x := D.emap_restr τ (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) x
  eextend σ hσ b ψ u := D.eextend (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) b ψ u
  eextend_face σ hσ b ψ u := D.eextend_face (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) b ψ u
  eextend_natural τ σ hσ b ψ u := D.eextend_natural τ (σ ≫ f) ((Face.holds_subst_iff φ f σ).mp hσ) b ψ u

/-- Forgetful isomorphism `GlueElem (D.pull f) σ → GlueElem D (σ ≫ f)`. -/
@[expose] public def GlueElem.unpull {K : CubeCat} (f : K ⟶ I) {L : CubeCat} {σ : L ⟶ K}
    (x : GlueElem (D.pull f) σ) : GlueElem D (σ ≫ f) where
  base := x.base
  face τ hτ := x.face τ ((Face.holds_subst_iff φ f (τ ≫ σ)).mpr hτ)
  face_nat h τ hτ := x.face_nat h τ ((Face.holds_subst_iff φ f (τ ≫ σ)).mpr hτ)
  coh τ hτ := x.coh τ ((Face.holds_subst_iff φ f (τ ≫ σ)).mpr hτ)

/-- Base-change naturality of `pshGlueFam_comp` under `GlueData.pull f`:
    composing in `D.pull f` along `g` equals composing in `D` along `g ≫ f`! -/
public theorem pshGlueFam_comp_pull {K : CubeCat} (f : K ⟶ I) {L : CubeCat}
    (g : CubeCat.prod L CubeCat.one ⟶ K) (ψ : Face L.dim)
    (u : Tube (pshGlueFam (D.pull f)) g ψ)
    (a₀ : GlueElem (D.pull f) (CubeCat.face0 L ≫ g))
    (hagree : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : ψ.holds τ),
      a₀.restr τ (CubeCat.face0 L ≫ g) = u.at0.val τ hτ) :
    GlueElem.unpull D f ((pshGlueFam_comp (D.pull f)).comp g ψ u a₀ hagree) =
    (pshGlueFam_comp D).comp (g ≫ f) ψ
      { val := fun τ hτ => GlueElem.unpull D f (u.val τ hτ)
        nat := fun h τ hτ => congrArg (GlueElem.unpull D f) (u.nat h τ hτ) }
      (GlueElem.unpull D f a₀)
      (fun τ hτ => congrArg (GlueElem.unpull D f) (hagree τ hτ)) := by
  let u' : Tube (pshGlueFam D) (g ≫ f) ψ :=
    { val := fun τ hτ => GlueElem.unpull D f (u.val τ hτ)
      nat := fun h τ hτ => congrArg (GlueElem.unpull D f) (u.nat h τ hτ) }
  let a₀' : GlueElem D (CubeCat.face0 L ≫ g ≫ f) := GlueElem.unpull D f a₀
  have hagree' : ∀ {M : CubeCat} (τ : M ⟶ L) (hτ : ψ.holds τ),
      a₀'.restr τ (CubeCat.face0 L ≫ g ≫ f) = u'.at0.val τ hτ :=
    fun τ hτ => congrArg (GlueElem.unpull D f) (hagree τ hτ)
  have hstep3 : ∀ {M : CubeCat} (σ : M ⟶ L) (hσ : φ.holds (σ ≫ CubeCat.face1 L ≫ g ≫ f)),
      step3Extend (D.pull f) g ψ u a₀ hagree σ ((Face.holds_subst_iff φ f _).mpr hσ) =
      step3Extend D (g ≫ f) ψ u' a₀' hagree' σ hσ := by
    intro M σ hσ
    dsimp only [step3Extend, GlueData.pull]
    have hface_eq : Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst g (Face.subst f φ)))) =
        Face.or (Face.subst σ ψ) (Face.subst σ (Face.forallOne (Face.subst (g ≫ f) φ))) := by
      rw [face_subst_comp]
    have hext_congr : ∀ (b : (B.fam.pull (σ ≫ CubeCat.face1 L ≫ g ≫ f)).fiber (𝟙 M))
        (χ₁ χ₂ : Face M.dim) (hχ : χ₁ = χ₂)
        (pf₁ : PartialFiber _ _ _ (𝟙 M) b χ₁) (pf₂ : PartialFiber _ _ _ (𝟙 M) b χ₂),
        (∀ {N} (τ : N ⟶ M) (h₁ : χ₁.holds τ) (h₂ : χ₂.holds τ), pf₁.val τ h₁ = pf₂.val τ h₂) →
        D.eextend (σ ≫ CubeCat.face1 L ≫ g ≫ f) hσ b χ₁ pf₁ =
        D.eextend (σ ≫ CubeCat.face1 L ≫ g ≫ f) hσ b χ₂ pf₂ := by
      rintro b _ _ rfl pf₁ pf₂ hv
      have : pf₁ = pf₂ := by
        rcases pf₁ with ⟨v₁, _⟩; rcases pf₂ with ⟨v₂, _⟩
        congr; funext N τ hτ; exact hv τ hτ hτ
      subst this; rfl
    refine hext_congr _ _ _ hface_eq _ _ fun {N} τ h₁ h₂ => ?_
    dsimp only [step3PartialFiber, PartialFiber.union]
    split_ifs with hψ
    · rfl
    · have hφ_lift : φ.holds (cubeLift (τ ≫ σ) ≫ g ≫ f) := by
        rcases (Face.holds_or_iff _ _ _).mp h₂ with hL | hR
        · exact False.elim (hψ ((Face.eq_top_iff_mid _).mp hL))
        · have hR' := (Face.holds_subst_iff _ σ τ).mp hR
          exact (Face.holds_subst_iff φ (g ≫ f) _).mp ((Face.holds_forallOne_iff _ _).mp hR')
      have hfill_eq : step2TFill (D.pull f) g ψ u a₀ hagree (τ ≫ σ) ((Face.holds_subst_iff φ f _).mpr hφ_lift) =
          step2TFill D (g ≫ f) ψ u' a₀' hagree' (τ ≫ σ) hφ_lift := by
        dsimp only [step2TFill, GlueData.pull]
        have hfc : ∀ (c : CompStruct (D.toHSFam (cubeLift (τ ≫ σ) ≫ g ≫ f) hφ_lift))
            (t₁ t₂ : Tube _ (𝟙 (CubeCat.prod N CubeCat.one)) (Face.subst (τ ≫ σ) ψ)) (_ht : t₁ = t₂)
            (b₁ b₂ : _) (_hb : b₁ = b₂) (ha₁ ha₂),
            c.fill (𝟙 _) (Face.subst (τ ≫ σ) ψ) t₁ b₁ ha₁ = c.fill (𝟙 _) (Face.subst (τ ≫ σ) ψ) t₂ b₂ ha₂ := by
          rintro _ _ _ rfl _ _ rfl _ _; rfl
        exact hfc _ (step2TTube (D.pull f) g ψ u (τ ≫ σ) ((Face.holds_subst_iff φ f _).mpr hφ_lift))
          (step2TTube D (g ≫ f) ψ u' (τ ≫ σ) hφ_lift) (PartialElem.ext fun _ _ => rfl)
          (step2TBase (D.pull f) g a₀ (τ ≫ σ) ((Face.holds_subst_iff φ f _).mpr hφ_lift))
          (step2TBase D (g ≫ f) a₀' (τ ≫ σ) hφ_lift)
          (eq_of_heq ((GlueData.tcast_heq (D.pull f) _ _).trans (GlueData.tcast_heq D _ _).symm)) _ _
      apply FiberElem.ext
      · dsimp only [step2T1, GlueData.pull]
        exact eq_of_heq ((GlueData.tcast_heq (D.pull f) _ _).trans
          ((heq_of_eq (congrArg (D.trestr (CubeCat.face1 N) _ _) hfill_eq)).trans
            (GlueData.tcast_heq D _ _).symm))
      · dsimp only [step2Omega, GlueData.pull]
        have hbc : ∀ (χ : Face (CubeCat.prod N CubeCat.one).dim)
            (t₁ t₂ : Tube B.fam (cubeLift (CubeCat.wk N) ≫ cubeLift (τ ≫ σ) ≫ g ≫ f) χ) (_ht : t₁ = t₂)
            (b : _) (ha₁ ha₂),
            B.comp.comp (cubeLift (CubeCat.wk N) ≫ cubeLift (τ ≫ σ) ≫ g ≫ f) χ t₁ b ha₁ =
            B.comp.comp (cubeLift (CubeCat.wk N) ≫ cubeLift (τ ≫ σ) ≫ g ≫ f) χ t₂ b ha₂ := by
          rintro _ _ _ rfl _ _ _; rfl
        refine congrArg (cast _) (hbc _ _ _ (PartialElem.ext fun τ₁ hτ₁ => ?_) _ _ _)
        dsimp only [PartialElem.union, PartialElem.ofTotal]
        by_cases hc1 : (Face.subst τ₁ ((Face.subst (CubeCat.prod N CubeCat.one).wk (Face.eq0 (CubeCat.snd N CubeCat.one 0))).or
            (Face.subst (CubeCat.prod N CubeCat.one).wk (Face.eq1 (CubeCat.snd N CubeCat.one 0))))).1 (fun _ => .mid) = true
        · simp only [hc1, ↓reduceDIte]
          by_cases hc2 : (Face.subst τ₁ (Face.subst (CubeCat.prod N CubeCat.one).wk (Face.eq0 (CubeCat.snd N CubeCat.one 0)))).1 (fun _ => .mid) = true
          · simp only [hc2, ↓reduceDIte]
            exact congrArg (fun x => B.fam.restr τ₁ _ (B.fam.restr (cubeLift (CubeCat.wk N)) _ (D.emap _ _ x))) hfill_eq
          · simp [hc2]
            have hbf : (B.pull f).comp.fill g ψ (unglueTube (D.pull f) g ψ u) a₀.base
                (fun τ' hτ' => congrArg GlueElem.base (hagree τ' hτ')) =
                B.comp.fill (g ≫ f) ψ (unglueTube D (g ≫ f) ψ u') a₀'.base
                (fun τ' hτ' => congrArg GlueElem.base (hagree' τ' hτ')) := by
              dsimp only [FibFam.pull, CompStruct.pull, CompStruct.fill]
              have hcc : ∀ (χ : Face (CubeCat.prod L CubeCat.one).dim)
                  (t₁ t₂ : Tube B.fam (CompStruct.connMeet L ≫ g ≫ f) χ) (_ht : t₁ = t₂)
                  (b : _) (ha₁ ha₂),
                  B.comp.comp (CompStruct.connMeet L ≫ g ≫ f) χ t₁ b ha₁ =
                  B.comp.comp (CompStruct.connMeet L ≫ g ≫ f) χ t₂ b ha₂ := by
                rintro _ _ _ rfl _ _ _; rfl
              exact congrArg (cast _) (hcc _ _ _ (PartialElem.ext fun τ₂ hτ₂ => by
                dsimp only [PartialElem.union, CompStruct.fillTubeLeft, CompStruct.fillTubeRight]
                split_ifs <;> rfl) _ _ _)
            exact congrArg (fun x => B.fam.restr τ₁ _ (B.fam.restr (cubeLift (CubeCat.wk N) ≫ cubeLift (τ ≫ σ)) (g ≫ f) x)) hbf
        · simp [hc1]; rfl
  apply GlueElem.ext
  · dsimp only [GlueElem.unpull, pshGlueFam_comp, step4B1]
    have hface_eq : Face.or (Face.subst (CubeCat.face1 L ≫ g) (Face.subst f φ)) ψ =
        Face.or (Face.subst (CubeCat.face1 L ≫ g ≫ f) φ) ψ := by
      rw [face_subst_comp, Category.assoc]
    have hcomp_congr : ∀ (χ₁ χ₂ : Face L.dim) (_hχ : χ₁ = χ₂)
        (t₁ : Tube B.fam (CubeCat.wk L ≫ CubeCat.face1 L ≫ g ≫ f) χ₁)
        (t₂ : Tube B.fam (CubeCat.wk L ≫ CubeCat.face1 L ≫ g ≫ f) χ₂)
        (b₁ b₂ : B.fam.fiber (CubeCat.face0 L ≫ CubeCat.wk L ≫ CubeCat.face1 L ≫ g ≫ f))
        (_hb : b₁ = b₂) (ha₁ ha₂),
        (∀ {N} (τ : N ⟶ CubeCat.prod L CubeCat.one)
          (h₁ : (Face.subst (CubeCat.wk L) χ₁).holds τ)
          (h₂ : (Face.subst (CubeCat.wk L) χ₂).holds τ), t₁.val τ h₁ = t₂.val τ h₂) →
        B.comp.comp (CubeCat.wk L ≫ CubeCat.face1 L ≫ g ≫ f) χ₁ t₁ b₁ ha₁ =
        B.comp.comp (CubeCat.wk L ≫ CubeCat.face1 L ≫ g ≫ f) χ₂ t₂ b₂ ha₂ := by
      rintro _ _ rfl t₁ t₂ _ _ rfl ha₁ ha₂ hv
      have : t₁ = t₂ := PartialElem.ext fun τ hτ => hv τ hτ hτ
      subst this; rfl
    refine congrArg (cast _) (hcomp_congr _ _ hface_eq _ _ _ _ ?_ _ _ fun {N} τ h₁ h₂ => ?_)
    · have hbc : ∀ (t₁ t₂ : Tube B.fam (g ≫ f) ψ) (_ht : t₁ = t₂) (b : _) (ha₁ ha₂),
          B.comp.comp (g ≫ f) ψ t₁ b ha₁ = B.comp.comp (g ≫ f) ψ t₂ b ha₂ := by
        rintro _ _ rfl _ _ _; rfl
      exact congrArg (cast _) (hbc _ _ (PartialElem.ext fun _ _ => rfl) _ _ _)
    dsimp only [PartialElem.union]
    have hcond : (Face.subst τ (Face.subst (CubeCat.wk L) (Face.subst (CubeCat.face1 L ≫ g) (Face.subst f φ)))).1 (fun _ => .mid) =
        (Face.subst τ (Face.subst (CubeCat.wk L) (Face.subst (CubeCat.face1 L ≫ g ≫ f) φ))).1 (fun _ => .mid) := by
      rw [face_subst_comp (CubeCat.face1 L ≫ g) f φ, Category.assoc]
    by_cases hc : (Face.subst τ (Face.subst (CubeCat.wk L) (Face.subst (CubeCat.face1 L ≫ g) (Face.subst f φ)))).1 (fun _ => .mid) = true
    · have hc' : (Face.subst τ (Face.subst (CubeCat.wk L) (Face.subst (CubeCat.face1 L ≫ g ≫ f) φ))).1 (fun _ => .mid) = true :=
        hcond ▸ hc
      simp only [hc, hc', ↓reduceDIte]
      have hφ_rhs : φ.holds ((τ ≫ CubeCat.wk L) ≫ CubeCat.face1 L ≫ g ≫ f) :=
        (Face.holds_subst_iff φ _ (τ ≫ CubeCat.wk L)).mp
          ((Face.holds_subst_iff _ (CubeCat.wk L) τ).mp ((Face.eq_top_iff_mid _).mpr hc'))
      exact congrArg (fun x => cast _ (B.fam.restr (CubeCat.pair (𝟙 N) (τ ≫ CubeCat.snd L CubeCat.one ≫ CubeCat.rev)) _ x.path))
        (hstep3 (τ ≫ CubeCat.wk L) hφ_rhs)
    · have hc' : ¬ (Face.subst τ (Face.subst (CubeCat.wk L) (Face.subst (CubeCat.face1 L ≫ g ≫ f) φ))).1 (fun _ => .mid) = true :=
        fun h' => hc (hcond.symm ▸ h')
      simp only [hc, hc']
      rfl
  · intro M σ hσ
    dsimp only [GlueElem.unpull, pshGlueFam_comp]
    exact congrArg FiberElem.val (hstep3 σ hσ)

end Cubical

end GlueComp
