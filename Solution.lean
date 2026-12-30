module

public import WOW281Parameters
public import WOW281Twin
public import WOW281Attain

/-!
# Maximum signed error in Written on the Wall II, Problem 281

All graph parameters are attained extrema. The maximum is taken over
all connected finite simple graphs of each order n ≥ 3.
-/
@[expose] public section
namespace MaxInd.WOW281

variable {V : Type}

def graph (L : List V) (A : V → V → Prop) : Prop :=
  L.Nodup ∧ (∀ v, v ∈ L) ∧ (∀ x y, A x y → A y x) ∧
    (∀ x, ¬ A x x) ∧ connected A

def parameters (L : List V) (A : V → V → Prop) (g m e f : Nat) : Prop :=
  hasTotalDomination L A g ∧ hasMatchingNumber A m ∧ hasMinFrequency L A e f

def errorAt (n : Nat) (d : Int) : Prop :=
  ∃ (W : Type) (L : List W) (A : W → W → Prop) (g m e f : Nat),
    L.length = n ∧ graph L A ∧ parameters L A g m e f ∧
      (g : Int) - (m : Int) - (f : Int) = d

def target (n : Nat) : Int := max 0 (((n : Int) - 10) / 3)

theorem wellDefined (L : List V) (A : V → V → Prop) (G : graph L A)
    (hn : 3 ≤ L.length) :
    ∃ g m e f, parameters L A g m e f ∧
      ∀ g' m' e' f', parameters L A g' m' e' f' →
        g = g' ∧ m = m' ∧ e = e' ∧ f = f' := by
  obtain ⟨a,b,c,d,h⟩ := G
  obtain ⟨g,m,e,f,H⟩ := dataExists L A a b c d h (by omega)
  refine ⟨g,m,e,f,⟨H.total,H.matchNum,H.localFreq⟩,?_⟩
  rintro g' m' e' f' ⟨hg,hm,he⟩
  exact dataUnique H ⟨a,b,c,d,hg,hm,he⟩

theorem maximumError (n : Nat) (hn : 3 ≤ n) :
    errorAt n (target n) ∧ ∀ d : Int, errorAt n d → d ≤ target n := by
  have eq : target n = (Arithmetic.cap n : Int) := by
    unfold target Arithmetic.cap
    omega
  rw [eq]
  constructor
  · obtain ⟨W,L,A,g,m,e,f,hl,hc,H,he⟩ := Attain.allOrders n hn
    exact ⟨W,L,A,g,m,e,f,hl,⟨H.nodup,H.cover,H.symm,H.irreflexive,hc⟩,
      ⟨H.total,H.matchNum,H.localFreq⟩,he⟩
  · rintro d ⟨W,L,A,g,m,e,f,rfl,⟨a,b,c,i,cn⟩,⟨hg,hm,he⟩,rfl⟩
    have G : Small.GraphData L A g m e f := ⟨a,b,c,i,hg,hm,he⟩
    have upper := Reduction.upper G cn
    omega

theorem violationOrders (n : Nat) (hn : 3 ≤ n) :
    (∃ d : Int, errorAt n d ∧ 0 < d) ↔ 13 ≤ n := by
  obtain ⟨h,hu⟩ := maximumError n hn
  constructor
  · rintro ⟨d,hg,hd⟩
    have e := hu d hg
    unfold target at e
    omega
  · intro h13
    exact ⟨_, h, by unfold target; omega⟩

end MaxInd.WOW281
