import AWGNHistoryRetainedGuardPlaneRoutes
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

-- Route three prepared groups without treating the third group as a raw site.
set_option maxHeartbeats 14000000 in
theorem prepared_triple_plane_witness {m n f : Nat}
    (ar : Fin 3→Nat) (W : Nat→Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (τ : Nat→Nat) (ts : StrictSteps τ) (sp : ∀ t,0<s (τ t))
    (A : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (sep : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (α : Nat→(i : Fin 3)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤α t i j) (am : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ j,good (F j))
    (fa : ∀ i j a,F i≠A j a)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (F i)) (Z (τ t) (F j))≤K)
    (C : Fin 3→Fin (n+7)→R) (g : Fin 3→R)
    (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (N : Fin (n+5)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (CN : ∀ i j,dot (N j) (C i)=0) (yN : ∀ i j,dot (N j) (y i)=0) :
    let U := fun t i=>coordinates (fun a=>Z (τ t) (A i a)) (α t i)
    let L := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>L t i) 0
    (∀ i,RealConverges (fun t=>w t i) (g i)) →
    (∀ i j,RealConverges (fun t=>w t i*L t i j) (C i j)) →
    Nonempty (DependentSizedSubtargetWitness 3 good Z F (f+1)) ∨ ThreeGuardPlaneCircuit C g y := by
  intro U L w wl vl
  let raw : Nat→Fin (3+f)→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i))
  let proj : Nat→Fin (3+f)→Fin (n+7)→R := fun t=>Fin.addCases (L t) (fun i=>Z (τ t) (F i))
  let v : Fin (3+f)→Fin (n+7)→R := Fin.addCases C y
  let weight : Fin (3+f)→R := Fin.addCases g (fun _ : Fin f=>1)
  let ω : Nat→Fin (3+f)→R := fun t=>Fin.addCases (w t) (fun _ : Fin f=>1)
  have ort i j : dot (N j) (v i)=0 :=
    Fin.addCases (motive:=fun i=>dot (N j) (v i)=0)
      (fun i=>by simpa only [v,Fin.addCases_left] using CN i j)
      (fun i=>by simpa only [v,Fin.addCases_right] using yN i j) i
  have pos t i : 0<ω t i :=
    Fin.addCases (motive:=fun i=>0<ω t i)
      (fun i=>by simpa only [ω,w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>L t i) 0)
      (fun _=>by simp only [ω,Fin.addCases_right];grind only) i
  have nz i : weight i=0→∃ j,v i j≠0 :=
    Fin.addCases (motive:=fun i=>weight i=0→∃ j,v i j≠0)
      (fun i=>by simpa only [weight,v,Fin.addCases_left] using Cn i)
      (fun _ h=>by simp only [weight,Fin.addCases_right] at h;grind only) i
  have wlim i : RealConverges (fun t=>ω t i) (weight i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i) (weight i))
      (fun i=>by simpa only [ω,weight,Fin.addCases_left] using wl i)
      (fun _=>by simpa only [ω,weight,Fin.addCases_right] using limit_const (1:R)) i
  have vlim i j : RealConverges (fun t=>ω t i*proj t i j) (v i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i*proj t i j) (v i j))
      (fun i=>by simpa only [ω,proj,v,Fin.addCases_left] using vl i j)
      (fun i=>by simpa only [ω,proj,v,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl i j) i
  have rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (raw t i) (raw t j))
      (fun t=>dot (proj t i) (proj t j)) K :=
    prepared_block_family_relative_scores (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o
      good (fun t=>s (τ t)) K S sp A ag sep α ap am P F fg fa cap
  have out := three_prepared_compact_plane_with_guard (n:=n+5) N Ni raw proj K ω weight v ort pos nz wlim vlim rel
    (fun j=>by simp only [weight,Fin.addCases_right])
  rcases out with edges|circuit
  · exact Or.inl ⟨⟨τ,ts,ar,A,ag,sep,(fun i a j=>Ne.symm (fa j i a)),α,ap,am,edges⟩⟩
  · exact Or.inr (by simpa only [ThreeGuardPlaneCircuit,v,weight,Fin.addCases_left,Fin.addCases_right] using circuit)
end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
