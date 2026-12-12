import AWGNCompactNormalDimensionNoGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldProjection (CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem prepared_family_three_space_with_guard_family {m n f q r : Nat}
    (ar : Fin q→Nat) (W : Nat→Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (τ : Nat→Nat) (_ts : StrictSteps τ) (sp : ∀ t,0<s (τ t))
    (A : (i : Fin q)→Fin (ar i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (sep : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (α : Nat→(i : Fin q)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤α t i j) (am : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (A i) (fun t=>α t i))
    (D : Fin r→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (fg : ∀ j,good (Fin.addCases D F j))
    (fa : ∀ i j a,Fin.addCases D F i≠A j a)
    (cap : ∀ t i j,i≠j→dot (Z (τ t) (Fin.addCases D F i)) (Z (τ t) (Fin.addCases D F j))≤K)
    (C : Fin q→Fin (n+7)→R) (g : Fin q→R)
    (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (d : Fin r→Fin (n+7)→R) (dn : ∀ a,∃ i,d a i≠0)
    (dw : ∀ a,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D a)) 0) 0)
    (dl : ∀ a i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D a)) 0*Z (τ t) (D a) i) (d a i))
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (CN : ∀ i j,dot (N j) (C i)=0) (yN : ∀ i j,dot (N j) (y i)=0)
    (dN : ∀ a j,dot (N j) (d a)=0) :
    let U := fun t i=>coordinates (fun a=>Z (τ t) (A i a)) (α t i)
    let L := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>L t i) 0
    (∀ i,RealConverges (fun t=>w t i) (g i)) →
    (∀ i j,RealConverges (fun t=>w t i*L t i j) (C i j)) →
    let V : Fin (q+(r+f))→Fin (n+7)→R := Fin.addCases C (Fin.addCases d y)
    let wgt : Fin (q+(r+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin r=>(0:R)) (fun _ : Fin f=>1))
    HasTargetDotEdges (q+(r+f)-3) (fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (Fin.addCases D F i))) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (q+(r+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,wgt (I i)=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
      (a=3→∀ j,(∀ i,I i≠j)→0<wgt j ∧ V j=(fun _=>0)) := by
  intro U L w wl vl V wgt
  let raw : Nat→Fin (q+(r+f))→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (Fin.addCases D F i))
  let proj : Nat→Fin (q+(r+f))→Fin (n+7)→R := fun t=>Fin.addCases (L t) (fun i=>Z (τ t) (Fin.addCases D F i))
  let v : Fin (q+(r+f))→Fin (n+7)→R := Fin.addCases C (Fin.addCases d y)
  let weight : Fin (q+(r+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin r=>(0:R)) (fun _ : Fin f=>1))
  let ω : Nat→Fin (q+(r+f))→R := fun t=>Fin.addCases (w t)
    (Fin.addCases (fun a=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) (D a)) 0) (fun _ : Fin f=>1))
  have ort i j : dot (N j) (v i)=0 :=
    Fin.addCases (motive:=fun i=>dot (N j) (v i)=0)
      (fun i=>by simpa only [v,Fin.addCases_left] using CN i j)
      (fun i=>Fin.addCases (motive:=fun i=>dot (N j) (v (Fin.natAdd q i))=0)
        (fun a=>by simpa only [v,Fin.addCases_right,Fin.addCases_left] using dN a j)
        (fun a=>by simpa only [v,Fin.addCases_right] using yN a j) i) i
  have pos t i : 0<ω t i :=
    Fin.addCases (motive:=fun i=>0<ω t i)
      (fun i=>by simpa only [ω,w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>L t i) 0)
      (fun i=>Fin.addCases (motive:=fun i=>0<ω t (Fin.natAdd q i))
        (fun a=>by simpa only [ω,Fin.addCases_right,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Z (τ t) (D a)) 0)
        (fun _=>by simp only [ω,Fin.addCases_right];grind only) i) i
  have nz i : weight i=0→∃ j,v i j≠0 :=
    Fin.addCases (motive:=fun i=>weight i=0→∃ j,v i j≠0)
      (fun i=>by simpa only [weight,v,Fin.addCases_left] using Cn i)
      (fun i=>Fin.addCases (motive:=fun i=>weight (Fin.natAdd q i)=0→∃ j,v (Fin.natAdd q i) j≠0)
        (fun a _=>by simpa only [v,Fin.addCases_right,Fin.addCases_left] using dn a)
        (fun _ h=>by simp only [weight,Fin.addCases_right] at h;grind only) i) i
  have wlim i : RealConverges (fun t=>ω t i) (weight i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i) (weight i))
      (fun i=>by simpa only [ω,weight,Fin.addCases_left] using wl i)
      (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd q i)) (weight (Fin.natAdd q i)))
        (fun a=>by simpa only [ω,weight,Fin.addCases_right,Fin.addCases_left] using dw a)
        (fun _=>by simpa only [ω,weight,Fin.addCases_right] using limit_const (1:R)) i) i
  have vlim i j : RealConverges (fun t=>ω t i*proj t i j) (v i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i*proj t i j) (v i j))
      (fun i=>by simpa only [ω,proj,v,Fin.addCases_left] using vl i j)
      (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd q i)*proj t (Fin.natAdd q i) j)
        (v (Fin.natAdd q i) j))
        (fun a=>by simpa only [ω,proj,v,Fin.addCases_right,Fin.addCases_left] using dl a j)
        (fun a=>by simpa only [ω,proj,v,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl a j) i) i
  have rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (raw t i) (raw t j))
      (fun t=>dot (proj t i) (proj t j)) K :=
    prepared_block_family_relative_scores (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o
      good (fun t=>s (τ t)) K S sp A ag sep α ap am P (Fin.addCases D F) fg fa cap
  rcases compact_normal_dimension_no_guards (n:=n+4) (d:=3) N Ni raw proj K ω weight v ort pos nz wlim vlim rel with
    edges|⟨a,I,c,lo,hi,Ii,iz,cp,cz,bi,ext,full⟩
  · exact Or.inl edges
  · exact Or.inr ⟨a,I,c,lo,hi,Ii,iz,cp,cz,bi,ext,fun e j no=>⟨(full e j no).1,(full e j no).2.1⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
