import WorldModels.Equiv

/-! World-model refinement blocks (hott0). A refinement carries one record into another without loss
of what the receiver relies on: the detailed record splits (an equivalence, `WMEquiv`) into the part
the receiver sees and the detail it drops, and the part it sees embeds into the receiver's record
(`WMEmbed`: a map with a left inverse, so nothing it carries is lost). No theory axiom is used. -/

noncomputable section
set_option maxHeartbeats 4000000
namespace HoTT0

-- A map with a left inverse: g (f a) = a for every a.
hott0 def WMEmbed (A B : Type) : Type := Σ (f : A → B), Σ (g : B → A), isSection₀₀ f g

-- Every equivalence is an embedding.
hott0 def wm_embed_of_equiv {A B : Type} (e : WMEquiv A B) : WMEmbed A B :=
  ⟨e.1, ⟨e.2.1, e.2.2.2.1⟩⟩

hott0 def wm_embed_comp {A B C : Type} (m : WMEmbed A B) (m' : WMEmbed B C) : WMEmbed A C :=
  ⟨fun a => m'.1 (m.1 a),
   ⟨fun c => m.2.1 (m'.2.1 c),
    fun a => (ap m.2.1 (m'.2.2 (m.1 a))).trans₀ (m.2.2 a)⟩⟩

hott0 def wm_embed_pair {A B C D : Type} (m : WMEmbed A C) (m' : WMEmbed B D) :
    WMEmbed (Σ (_ : A), B) (Σ (_ : C), D) :=
  ⟨fun p => ⟨m.1 p.1, m'.1 p.2⟩,
   ⟨fun q => ⟨m.2.1 q.1, m'.2.1 q.2⟩,
    fun p => @ap₂ A B (Σ (_ : A), B) (fun (x : A) (y : B) => (⟨x, y⟩ : Σ (_ : A), B))
      (m.2.1 (m.1 p.1)) p.1 (m'.2.1 (m'.1 p.2)) p.2 (m.2.2 p.1) (m'.2.2 p.2)⟩⟩

end HoTT0
