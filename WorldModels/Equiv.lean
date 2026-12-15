import HoTTLeanTest.magma

/-! World-model equivalence building blocks (hott0). Record types are right-nested Σ;
each block is checked once, certificates only compose them. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace HoTT0

hott0 def WMEquiv (A B : Type) : Type := Σ (f : A → B), isEquiv₀₀ f

hott0 def wm_id (A : Type) : WMEquiv A A :=
  ⟨fun a => a, ⟨fun a => a, ⟨fun a => a, ⟨fun _ => Identity.rfl₀, fun _ => Identity.rfl₀⟩⟩⟩⟩

hott0 def wm_comp {A B C : Type} (e : WMEquiv A B) (e' : WMEquiv B C) : WMEquiv A C :=
  ⟨fun a => e'.1 (e.1 a),
   ⟨fun c => e.2.1 (e'.2.1 c),
    ⟨fun c => e.2.2.1 (e'.2.2.1 c),
     ⟨fun a => (ap e.2.1 (e'.2.2.2.1 (e.1 a))).trans₀ (e.2.2.2.1 a),
      fun c => (ap e'.1 (e.2.2.2.2 (e'.2.2.1 c))).trans₀ (e'.2.2.2.2 c)⟩⟩⟩⟩

hott0 def wm_pair {A B C D : Type} (e : WMEquiv A C) (e' : WMEquiv B D) :
    WMEquiv (Σ (_ : A), B) (Σ (_ : C), D) :=
  ⟨fun p => ⟨e.1 p.1, e'.1 p.2⟩,
   ⟨fun q => ⟨e.2.1 q.1, e'.2.1 q.2⟩,
    ⟨fun q => ⟨e.2.2.1 q.1, e'.2.2.1 q.2⟩,
     ⟨fun p => @ap₂ A B (Σ (_ : A), B) (fun (x : A) (y : B) => (⟨x, y⟩ : Σ (_ : A), B))
        (e.2.1 (e.1 p.1)) p.1 (e'.2.1 (e'.1 p.2)) p.2 (e.2.2.2.1 p.1) (e'.2.2.2.1 p.2),
      fun q => @ap₂ C D (Σ (_ : C), D) (fun (x : C) (y : D) => (⟨x, y⟩ : Σ (_ : C), D))
        (e.1 (e.2.2.1 q.1)) q.1 (e'.1 (e'.2.2.1 q.2)) q.2 (e.2.2.2.2 q.1) (e'.2.2.2.2 q.2)⟩⟩⟩⟩

hott0 def wm_swap (A B : Type) : WMEquiv (Σ (_ : A), B) (Σ (_ : B), A) :=
  ⟨fun p => ⟨p.2, p.1⟩, ⟨fun q => ⟨q.2, q.1⟩, ⟨fun q => ⟨q.2, q.1⟩,
    ⟨fun _ => Identity.rfl₀, fun _ => Identity.rfl₀⟩⟩⟩⟩

-- (A × B) × C ≃ A × (B × C)
hott0 def wm_assoc (A B C : Type) : WMEquiv (Σ (_ : Σ (_ : A), B), C) (Σ (_ : A), Σ (_ : B), C) :=
  ⟨fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, ⟨fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩, ⟨fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩,
    ⟨fun _ => Identity.rfl₀, fun _ => Identity.rfl₀⟩⟩⟩⟩

hott0 def wm_assoc_inv (A B C : Type) : WMEquiv (Σ (_ : A), Σ (_ : B), C) (Σ (_ : Σ (_ : A), B), C) :=
  ⟨fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩, ⟨fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, ⟨fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩,
    ⟨fun _ => Identity.rfl₀, fun _ => Identity.rfl₀⟩⟩⟩⟩

end HoTT0
