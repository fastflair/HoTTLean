import WorldModels.Equiv

/-! World-model univalence blocks (hott0). From a record equivalence between sets, a path between
the record types (set univalence, `setUv₀₀`), and transport of any property along it. `setUv₀₀` is
sound together with `isGrpd₀_all` and `funext₀₀` in `GroupoidModel.SetModel.uHomSeq`
(`setModelHott₀Interp_wf_all`) and refuted in `GroupoidModel.uHomSeq`, so every declaration here
that uses it says so in its axiom list. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace HoTT0

-- A path between pairs from a path in each component.
hott0 def wm_pairPath {A B : Type} {a a' : A} {b b' : B} (p : Identity a a') (q : Identity b b') :
    Identity (⟨a, b⟩ : Σ (_ : A), B) ⟨a', b'⟩ :=
  @ap₂ A B (Σ (_ : A), B) (fun (x : A) (y : B) => (⟨x, y⟩ : Σ (_ : A), B)) a a' b b' p q

-- Every path between pairs is the pair of its component paths.
hott0 def wm_prod_eta {A B : Type} {w w' : Σ (_ : A), B} (p : Identity w w') :
    Identity p (wm_pairPath (ap (fun (v : Σ (_ : A), B) => v.1) p) (ap (fun (v : Σ (_ : A), B) => v.2) p)) :=
  @Identity.rec (Σ (_ : A), B) w
    (fun _ p' => Identity p' (wm_pairPath (ap (fun (v : Σ (_ : A), B) => v.1) p') (ap (fun (v : Σ (_ : A), B) => v.2) p')))
    Identity.rfl₀ w' p

-- A record of sets is a set.
hott0 def wm_isSet_prod {A B : Type} (hA : isSet₀ A) (hB : isSet₀ B) : isSet₀ (Σ (_ : A), B) :=
  fun w w' p q =>
    (wm_prod_eta p).trans₀
      ((@ap₂ (Identity w.1 w'.1) (Identity w.2 w'.2) (Identity w w')
          (fun (x : Identity w.1 w'.1) (y : Identity w.2 w'.2) => wm_pairPath x y)
          (ap (fun (v : Σ (_ : A), B) => v.1) p) (ap (fun (v : Σ (_ : A), B) => v.1) q)
          (ap (fun (v : Σ (_ : A), B) => v.2) p) (ap (fun (v : Σ (_ : A), B) => v.2) q)
          (hA w.1 w'.1 (ap (fun (v : Σ (_ : A), B) => v.1) p) (ap (fun (v : Σ (_ : A), B) => v.1) q))
          (hB w.2 w'.2 (ap (fun (v : Σ (_ : A), B) => v.2) p) (ap (fun (v : Σ (_ : A), B) => v.2) q))).trans₀
        (wm_prod_eta q).symm₀)

-- Set univalence: equivalent record types of sets are equal.
hott0 def wm_path {A B : Type} (hA : isSet₀ A) (hB : isSet₀ B) (e : WMEquiv A B) : Identity A B :=
  setUv₀₀_inv hA hB e

-- Anything stated about the target's records holds for the source's, along the path.
hott0 def wm_transport {A B : Type} (p : Identity A B) (P : Type → Type) (x : P B) : P A :=
  @Identity.rec Type B (fun X _ => P X) x A p.symm₁

end HoTT0
