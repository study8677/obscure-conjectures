import AWGNPreparedTriplePlaneWitness
import AWGNCompactNormalDimensionNoGuards

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

def CompactThreeSpaceCircuit {d z : Nat} (V : Fin z→Fin d→R) (g : Fin z→R) : Prop :=
  ∃ (a : Nat) (I : Fin (a+1)→Fin z) (c : Fin (a+1)→R),
    1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,g (I i)=0) ∧ (∀ i,0<c i) ∧
    coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0)

set_option maxHeartbeats 18500000 in
theorem prepared_triple_guard_three_space {m n f : Nat}
    (ar : Fin 3→Nat) (W : Nat→Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (τ : Nat→Nat) (ts : StrictSteps τ) (sp : ∀ t,0<s (τ t))
    (A : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (sep : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (α : Nat→(i : Fin 3)→Fin (ar i+1)→R)
    (ap : ∀ t i j,0≤α t i j) (am : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (A i) (fun t=>α t i))
    (D : CentroidBlock m) (dg : good D) (da : ∀ i a,D≠A i a)
    (F : Fin f→CentroidBlock m) (fg : ∀ j,good (F j)) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a) (df : ∀ j,D≠F j)
    (cap : ∀ t u v,good u→good v→u≠v→dot (Z (τ t) u) (Z (τ t) v)≤K)
    (C : Fin 3→Fin (n+7)→R) (g : Fin 3→R)
    (Cn : ∀ i,g i=0→∃ j,C i j≠0)
    (x : Fin (n+7)→R) (xn : ∃ j,x j≠0)
    (xw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0) 0)
    (xl : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0*Z (τ t) D j) (x j))
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) (y i j))
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (CN : ∀ i j,dot (N j) (C i)=0) (xN : ∀ j,dot (N j) x=0) (yN : ∀ i j,dot (N j) (y i)=0) :
    let U := fun t i=>coordinates (fun a=>Z (τ t) (A i a)) (α t i)
    let L := fun t i=>orthogonalResidual (fun j=>W (τ t) ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>L t i) 0
    (∀ i,RealConverges (fun t=>w t i) (g i)) →
    (∀ i j,RealConverges (fun t=>w t i*L t i j) (C i j)) →
    Nonempty (DependentSizedSubtargetWitness 4 good Z F (f+1)) ∨
    CompactThreeSpaceCircuit (Fin.addCases C (Fin.addCases (fun _ : Fin 1=>x) y))
      (Fin.addCases g (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))) := by
  intro U L w wl vl
  let D' : Fin (1+f)→CentroidBlock m := Fin.addCases (fun _ : Fin 1=>D) F
  have Dg a : good (D' a) :=
    Fin.addCases (motive:=fun a=>good (D' a))
      (fun _=>by simpa only [D',Fin.addCases_left] using dg)
      (fun a=>by simpa only [D',Fin.addCases_right] using fg a) a
  have Ds a i b : D' a≠A i b :=
    Fin.addCases (motive:=fun a=>D' a≠A i b)
      (fun _=>by simpa only [D',Fin.addCases_left] using da i b)
      (fun a=>by simpa only [D',Fin.addCases_right] using fa a i b) a
  have Di : Function.Injective D' :=
    fin_join_injective_disjoint _ _ (fun _ _ _=>Subsingleton.elim _ _) fi (fun _=>df)
  let raw : Nat→Fin (3+(1+f))→Fin (n+7)→R := fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (D' i))
  let proj : Nat→Fin (3+(1+f))→Fin (n+7)→R := fun t=>Fin.addCases (L t) (fun i=>Z (τ t) (D' i))
  let tail : Fin (1+f)→Fin (n+7)→R := Fin.addCases (fun _ : Fin 1=>x) y
  let v : Fin (3+(1+f))→Fin (n+7)→R := Fin.addCases C tail
  let hgt : Fin (1+f)→R := Fin.addCases (fun _ : Fin 1=>0) (fun _ : Fin f=>1)
  let weight : Fin (3+(1+f))→R := Fin.addCases g hgt
  let wd := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0
  let wsp : Nat→Fin (1+f)→R := fun t=>Fin.addCases (fun _ : Fin 1=>wd t) (fun _ : Fin f=>1)
  let ω : Nat→Fin (3+(1+f))→R := fun t=>Fin.addCases (w t) (wsp t)
  have ort i j : dot (N j) (v i)=0 :=
    Fin.addCases (motive:=fun i=>dot (N j) (v i)=0)
      (fun i=>by simpa only [v,Fin.addCases_left] using CN i j)
      (fun i=>Fin.addCases (motive:=fun i=>dot (N j) (v (Fin.natAdd 3 i))=0)
        (fun _=>by simpa only [v,tail,Fin.addCases_right,Fin.addCases_left] using xN j)
        (fun a=>by simpa only [v,tail,Fin.addCases_right] using yN a j) i) i
  have pos t i : 0<ω t i :=
    Fin.addCases (motive:=fun i=>0<ω t i)
      (fun i=>by simpa only [ω,w,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>L t i) 0)
      (fun i=>Fin.addCases (motive:=fun i=>0<ω t (Fin.natAdd 3 i))
        (fun _=>by simpa only [ω,wsp,wd,Fin.addCases_right,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Z (τ t) D) 0)
        (fun _=>by simp only [ω,wsp,Fin.addCases_right];grind only) i) i
  have nz i : weight i=0→∃ j,v i j≠0 :=
    Fin.addCases (motive:=fun i=>weight i=0→∃ j,v i j≠0)
      (fun i=>by simpa only [weight,v,Fin.addCases_left] using Cn i)
      (fun i=>Fin.addCases (motive:=fun i=>weight (Fin.natAdd 3 i)=0→∃ j,v (Fin.natAdd 3 i) j≠0)
        (fun _ _=>by simpa only [v,tail,Fin.addCases_right,Fin.addCases_left] using xn)
        (fun _ h=>by simp only [weight,hgt,Fin.addCases_right] at h;grind only) i) i
  have wlim i : RealConverges (fun t=>ω t i) (weight i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i) (weight i))
      (fun i=>by simpa only [ω,weight,Fin.addCases_left] using wl i)
      (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd 3 i)) (weight (Fin.natAdd 3 i)))
        (fun _=>by simpa only [ω,wsp,wd,weight,hgt,Fin.addCases_right,Fin.addCases_left] using xw)
        (fun _=>by simpa only [ω,wsp,weight,hgt,Fin.addCases_right] using limit_const (1:R)) i) i
  have vlim i j : RealConverges (fun t=>ω t i*proj t i j) (v i j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t i*proj t i j) (v i j))
      (fun i=>by simpa only [ω,proj,v,Fin.addCases_left] using vl i j)
      (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>ω t (Fin.natAdd 3 i)*proj t (Fin.natAdd 3 i) j) (v (Fin.natAdd 3 i) j))
        (fun _=>by simpa only [ω,wsp,wd,proj,D',v,tail,Fin.addCases_right,Fin.addCases_left] using xl j)
        (fun a=>by simpa only [ω,wsp,proj,D',v,tail,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yl a j) i) i
  have rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (raw t i) (raw t j))
      (fun t=>dot (proj t i) (proj t j)) K :=
    prepared_block_family_relative_scores (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t)) o
      good (fun t=>s (τ t)) K S sp A ag sep α ap am P D' Dg Ds
      (fun t i j ne=>cap t _ _ (Dg i) (Dg j) (fun h=>ne (Di h)))
  rcases compact_normal_dimension_no_guards (d:=3) N Ni raw proj K ω weight v ort pos nz wlim vlim rel with edges|step
  · apply Or.inl
    have ed : HasTargetDotEdges (f+1) raw := by simpa only [show 3+(1+f)-3=f+1 by omega] using edges
    have Feq t : (fun i=>Z (τ t) (D' i))=
        Fin.addCases (fun _ : Fin 1=>Z (τ t) D) (fun i=>Z (τ t) (F i)) := by
      funext i
      refine Fin.addCases (motive:=fun i=>Z (τ t) (D' i)=Fin.addCases
          (motive:=fun _=>Fin (n+7)→R) (fun _ : Fin 1=>Z (τ t) D) (fun i=>Z (τ t) (F i)) i) ?_ ?_ i
      · intro u; simp only [D',Fin.addCases_left]
      · intro u; simp only [D',Fin.addCases_right]
    exact append_guard_family_sized_witness ar good Z F A (fun _ : Fin 1=>D) ag (fun _=>dg) (fun _=>da)
      (fun _ _ _=>Subsingleton.elim _ _) sep (fun i a j=>Ne.symm (fa j i a)) (fun _=>df) τ ts α ap am
      (by simpa only [raw,Feq] using ed)
  · obtain ⟨a,I,c,al,ah,ii,iz,cp,cz,ci,out,_⟩ := step
    exact Or.inr ⟨a,I,c,al,ah,ii,iz,cp,cz,ci,out⟩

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
