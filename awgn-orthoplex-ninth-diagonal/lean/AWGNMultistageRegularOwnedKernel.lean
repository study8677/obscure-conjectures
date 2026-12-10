import AWGNPairRegularMixedGauges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg)

set_option maxHeartbeats 5800000 in
theorem multistage_regular_owned_kernel {lN d : Nat}
    (s a : Nat→R) (Z : Nat→Fin lN→Fin d→R) (N u θ : Nat→Fin lN→R)
    (K l h : R) (sp : ∀ t,0<s t) (ap : ∀ t,0<a t) (lp : 0<l) (h0 : 0≤h)
    (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i) (n0 : ∀ t i,0≤N t i)
    (lo : ∀ t i,l*a t*u t i≤θ t i) (hi : ∀ t i,θ t i≤h*a t*u t i)
    (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (entry : ∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j)))) :
    ∀ (i j : Fin lN) (E : Nat→R) (H G : R),0≤H→0≤G→
      (∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) →
      (i≠j→∀ t,realAbs (E t)≤G*(s t*s t)*(K-dot (Z t i) (Z t j))) →
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
  intro i j E H G H0 G0 c e
  have transfer (i j : Fin lN) (L : RealConverges (fun t=>realAbs (E t)*(u t j/s t)/(u t i/s t)) 0) :=
    nested_owned_reference_entry_transfer s (fun t=>u t i) (fun t=>u t j) (fun t=>θ t i) (fun t=>θ t j)
      a E l h sp (fun t=>up t i) (fun t=>up t j) (fun t=>tp t i) (fun t=>tp t j) ap lp h0
      (fun t=>lo t i) (fun t=>hi t j) L
  have coarse (i j : Fin lN) (C : NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>N t i) (fun t=>N t j))
      (E0 : ∀ t,realAbs (E t)≤H*(s t*s t)*N t i*N t j) :
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0 := by
    obtain ⟨la,ai,aj,L,P,lp,aip,ajp,L0,lo,hi,nL,nP,room⟩ := C.gauges
    apply transfer
    exact scaled_same_owner_entries_vanish s la ai aj _ _ _ _ L P E H
      sp lp aip ajp (fun t=>up t i) (fun t=>up t j) (fun t=>n0 t i) (fun t=>n0 t j)
      H0 L0 lo hi nL nP E0 room
  by_cases eij : i=j
  · subst j
    exact transfer _ _ (nested_owned_same_singleton_gram s _ _ E H sp (fun t=>up t i) c (shr i))
  rcases entry i j eij with C|S
  · exact coarse i j C c
  ·
    obtain ⟨g',h',η,lo',hi',C,gp,hp,ηp,lop,hi0,C0,lo1,hi1,bd,room⟩ := S.gauges
    exact nested_owned_sharp_pair_limit s g' h' η (fun t=>u t i) (fun t=>u t j)
      (fun t=>θ t i) (fun t=>θ t j) a E (fun t=>K-dot (Z t i) (Z t j))
      G C lo' hi' l h sp gp hp ηp (fun t=>up t i) (fun t=>up t j)
      (fun t=>tp t i) (fun t=>tp t j) ap G0 C0 lop hi0 lp h0
      lo1 hi1 (fun t=>lo t i) (fun t=>hi t j) (e eij) bd room

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
