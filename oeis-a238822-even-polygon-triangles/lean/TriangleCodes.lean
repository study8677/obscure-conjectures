import CatalogueCount

namespace A238822Even
open FiniteLists ResidueLift
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

def normalCode (p : Nat×Triple) : Nat×Triple := (2*p.1+(p.2.1%2),p.2)
def orientedCatalogue (k : Nat) : List (Nat×Triple) := (discreteCatalogue k).map normalCode

theorem normalCode_injective {a b : Nat×Triple} (h : normalCode a=normalCode b) : a=b := by
  have e := congrArg (fun u : Nat×Triple=>u.2) h
  change a.2=b.2 at e
  have T : 2*a.1+(a.2.1%2)=2*b.1+(b.2.1%2) := congrArg Prod.fst h
  rw [e] at T
  exact Prod.ext (by omega) e

theorem oriented_nodup (k : Nat) : (orientedCatalogue k).Nodup :=
  map_nodup (product_nodup List.nodup_range (filter_nodup (raw_radii_nodup (2*k)) _))
    (fun _ _ _ _ h=>normalCode_injective h)

theorem oriented_mem {k t : Nat} {r : Triple} :
    (t,r)∈orientedCatalogue k ↔ t<2*k ∧ t%2=r.1%2 ∧ r∈nondegenerateRadii k := by
  constructor
  · intro h
    obtain ⟨⟨j,s⟩,hm,e⟩ := List.mem_map.mp h
    have H := product_mem.mp hm
    have jB := List.mem_range.mp H.1
    change (2*j+s.1%2,s)=(t,r) at e
    rcases Prod.mk.inj e with ⟨et,rfl⟩
    exact ⟨by omega,by omega,H.2⟩
  · rintro ⟨tb,par,hr⟩
    exact List.mem_map.mpr ⟨(t/2,r),product_mem.mpr ⟨List.mem_range.mpr (by omega),hr⟩,
      Prod.ext (by change 2*(t/2)+r.1%2=t; omega) rfl⟩

theorem oriented_count {k : Nat} (hk : 0<k) :
    (orientedCatalogue k).length=k*((2*k+1)^3-(18*k-5+exceptionalPenalty k)) := by
  rw [orientedCatalogue,List.length_map,discrete_catalogue_count hk]

/-- Exact specification of the finite orientation/offset codes. Abstract
regular polygon recovery from this closed-segment system is a separate step. -/
theorem code_spec {k t : Nat} {r : Triple} (hk : 0<k)
    (x : A) (hx : IsExactRoot x (6*(2*k)))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    (t,r)∈orientedCatalogue k ↔
      t<2*k ∧ t%2=r.1%2 ∧ Proper (2*k) r ∧ PairBounds (2*k) r ∧ SameParity r ∧
      sumR (signed (6*(2*k)) r.1 r.2.1 r.2.2) (fun j=>x^j)≠0 := by
  rw [oriented_mem]
  simp only [nondegenerateRadii,without_mem]
  constructor
  · rintro ⟨tb,par,raw,nd⟩
    have H := raw_radii_mem.mp raw
    rcases r with ⟨a,b,c⟩
    rcases H.1 with ⟨a0,aB,b0,bB,c0,cB⟩
    dsimp at a0 aB b0 bB c0 cB
    have Z := even_radius_zero_shape k a b c hk a0 (by omega) b0 (by omega) c0 (by omega)
      x hx hInt dom
    exact ⟨tb,par,⟨a0,aB,b0,bB,c0,cB⟩,H.2.1,H.2.2,
      fun z=>nd ((degenerate_mem hk).mpr ⟨raw,Z.mp z⟩)⟩
  · rintro ⟨tb,par,pr,pb,ps,nd⟩
    have raw := raw_radii_mem.mpr ⟨pr,pb,ps⟩
    rcases r with ⟨a,b,c⟩
    rcases pr with ⟨a0,aB,b0,bB,c0,cB⟩
    dsimp at a0 aB b0 bB c0 cB
    have Z := even_radius_zero_shape k a b c hk a0 (by omega) b0 (by omega) c0 (by omega)
      x hx hInt dom
    exact ⟨tb,par,raw,fun e=>nd (Z.mpr ((degenerate_mem hk).mp e).2)⟩

end A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
