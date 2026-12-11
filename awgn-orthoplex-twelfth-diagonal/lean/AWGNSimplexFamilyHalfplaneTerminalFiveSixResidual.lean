import AWGNSimplexFamilyCompactHalfplaneGeometryFiveSixResidual
import AWGNNonacuteZeroDeterminant
import AWGNTargetDotEdgesInjectiveLift
import AWGNSimplexFamilyCompactLineRoutesFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)
open AwgnFieldProjection
open AwgnFieldToolkit

set_option maxHeartbeats 16000000 in
theorem simplex_family_halfplane_terminal_fiveSixResidual {m n f q k : Nat}
    (size : q+f=k+1)
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin q)→Fin (arity i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin q)→Fin (arity i)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 4→Sigma (fun i : Fin q=>Fin (arity i)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (DE : ∀ i,dot (v (A (pick i).1 (pick i).2)) (v D)=0)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let Raw := SimplexLineRawSixResidual Z τ A F (fun i=>(pk i).α)
    HasTargetDotEdges k Raw ∨
    (∃ i : Fin q,(pk i).weight=0 ∧ (∀ j,j≠i→0<(pk j).weight) ∧
      ∃ c : R,0<c ∧ (∀ j,(pk i).val j= -(c*v D j)) ∧
      (∀ j,j≠i→dot (v D) (pk j).val=0) ∧ (∀ j,dot (v D) (y j)=0) ∧
      (∀ i j,dot (v (A (pick i).1 (pick i).2)) (pk j).val=0) ∧
      (∀ i j,dot (v (A (pick i).1 (pick i).2)) (y j)=0)) ∨
    (∃ i j : Fin q,i≠j ∧ (pk i).weight=0 ∧ (pk j).weight=0) := by
  intro inv invL vL Raw
  let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
  let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
  let Proj : Nat→Fin (q+f)→Fin (n+6)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
  let L : Fin (q+f)→Fin (n+6)→R := Fin.addCases (fun i=>(pk i).val) y
  let g : Nat→Fin (q+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0) (fun _ : Fin f=>1)
  let g0 : Fin (q+f)→R := SimplexLineWeight (fun i=>(pk i).weight)
  obtain ⟨Qf,dpos,dd,dx,_,basisOrth,pol,dots,nonzero,rel⟩ := simplex_family_compact_halfplane_geometry_fiveSixResidual
    arity W W0 WL Z o good A ag dis F fg fi fd s K H Q S G fr ω v az l lp lz pick EI D dg dz dp da df DE
    τ ts pk y yL invL vL
  have wp t i : 0≤g t i := Fin.addCases (motive:=fun i=>0≤g t i)
    (fun a=>by simpa only [g,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>P t a) 0))
    (fun _=>by simp only [g,Fin.addCases_right];grind only) i
  have W0g i : 0≤g0 i := Fin.addCases (motive:=fun i=>0≤g0 i)
    (fun a=>by simpa only [g0,SimplexLineWeight,Fin.addCases_left] using (pk a).weight0)
    (fun _=>by simp only [g0,SimplexLineWeight,Fin.addCases_right];grind only) i
  have wL i : RealConverges (fun t=>g t i) (g0 i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>g t i) (g0 i))
      (fun a=>by simpa only [g,g0,SimplexLineWeight,Fin.addCases_left] using (pk a).weightL)
      (fun _=>by simpa only [g,g0,SimplexLineWeight,Fin.addCases_right] using limit_const (1:R)) i
  have pL i j : RealConverges (fun t=>g t i*Proj t i j) (L i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>g t i*Proj t i j) (L i j)) ?_ ?_ i
    · intro a
      simpa only [g,Proj,L,Fin.addCases_left] using (pk a).valL j
    · intro a
      simpa only [g,Proj,L,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using
        limit_along_strict_steps _ _ (yL a j) τ ts
  let cast := Fin.cast size.symm
  have castI : Function.Injective cast := fun i j h=>Fin.ext (congrArg (fun i : Fin (q+f)=>i.val) h)
  have rel' i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j))
      (fun t=>dot (Proj t i) (Proj t j)) K := rel i j ne
  have route := compact_halfplane_terminal_dispatch (fun t i=>Raw t (cast i)) (fun t i=>Proj t (cast i))
    (fun t i=>g t (cast i)) (fun i=>g0 (cast i)) (fun t i=>wp t _) (fun i=>W0g _)
    (fun i=>L (cast i)) Qf K (fun i j=>dots _ _) (fun i=>wL _) (fun i j=>pL _ j)
    (fun i j h=>rel' _ _ (fun e=>h (castI e))) (Qf (v D)) dpos (fun i=>pol _)
  have recover (i : Fin (q+f)) : g0 i=0→∃ j,i=Fin.castAdd f j := by
    refine Fin.addCases (motive:=fun i=>g0 i=0→∃ j,i=Fin.castAdd f j)
      (fun a _=>⟨a,rfl⟩) ?_ i
    intro a h
    have E : (1:R)=0 := by simpa only [g0,SimplexLineWeight,Fin.addCases_right] using h
    grind only
  rcases route with Ed | ⟨j,_,_,_,Ed⟩ | ⟨j,jz,oth,det⟩ | ⟨i,j,ij,iz,jz⟩
  · exact Or.inl (target_dot_edges_injective_lift Raw cast castI Ed)
  · exact Or.inl (target_dot_edges_injective_lift Raw (fun i=>cast (finExcept j i))
      (fun a b e=>finExcept_injective j (castI e)) Ed)
  · obtain ⟨a,ha⟩ := recover (cast j) jz
    have h : (pk a).weight=0 := by
      have J := jz
      rwa [ha,show g0 (Fin.castAdd f a)=(pk a).weight by simp only [g0,SimplexLineWeight,Fin.addCases_left]] at J
    have pos b (ne : b≠a) : 0<(pk b).weight := by
      let T := Fin.cast size (Fin.castAdd f b)
      have Eq : cast T=Fin.castAdd f b := Fin.ext rfl
      have ne' : T≠j := by
        intro e
        have E := congrArg cast e
        rw [Eq,ha] at E
        exact ne (Fin.ext (congrArg (fun x : Fin (q+f)=>x.val) E))
      have Y := oth T ne'
      rw [Eq] at Y
      simpa only [g0,SimplexLineWeight,Fin.addCases_left] using Y
    have det' : dot (v D) (v D)*dot (L (cast j)) (L (cast j))-dot (v D) (L (cast j))*dot (v D) (L (cast j))≤0 := by
      rwa [dd,dots,dx] at det
    have capD : dot (v D) (L (cast j))≤0 := by have C := pol (cast j);rwa [dx] at C
    obtain ⟨c,cp,cv⟩ := normal_nonacute_nonzero_det_nonpositive_opposed (v D) (L (cast j))
      dp (nonzero _ jz) capD det'
    have PZ (i : Fin (q+f)) (ne : i≠cast j) : dot (v D) (L i)=0 := by
      have H := pol i
      rw [dx] at H
      have T := normalized_relative_pair_score_nonpositive
        (fun t=>dot (Raw t (cast j)) (Raw t i)) (fun t=>Proj t (cast j)) (fun t=>Proj t i)
        (fun t=>g t (cast j)) (fun t=>g t i) K (g0 (cast j)) (g0 i) (L (cast j)) (L i)
        (rel' _ _ (Ne.symm ne)) (fun t=>wp t _) (fun t=>wp t _) (wL _) (wL _)
        (by rw [jz,AwgnFieldToolkit.zero_mul]) (pL _) (pL i)
      have E : L (cast j)=(fun l=>(-c)*v D l) := by
        funext l
        rw [cv]
        grind only
      rw [E,dot_scale_left_real] at T
      by_cases Z : dot (v D) (L i)=0
      · exact Z
      · have H := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v D) (L i)) by grind only)
        grind only
    have bD b (ne : b≠a) : dot (v D) (pk b).val=0 := by
      have H : Fin.castAdd f b≠cast j := by
        rw [ha]
        intro e
        exact ne (Fin.ext (congrArg (fun i : Fin (q+f)=>i.val) e))
      simpa only [L,Fin.addCases_left] using PZ _ H
    have yD b : dot (v D) (y b)=0 := by
      have E : Fin.natAdd q b≠cast j := by
        rw [ha]
        intro e
        have W := congrArg (fun i : Fin (q+f)=>i.val) e
        change q+b.val=a.val at W
        have hh := a.isLt
        omega
      simpa only [L,Fin.addCases_right] using PZ _ E
    refine Or.inr (Or.inl ⟨a,h,pos,c,cp,fun l=>by simpa only [ha,L,Fin.addCases_left] using cv l,bD,yD,?_,?_⟩)
    · intro i j
      simpa only [L,Fin.addCases_left] using basisOrth i (Fin.castAdd f j)
    · intro i j
      simpa only [L,Fin.addCases_right] using basisOrth i (Fin.natAdd q j)
  · obtain ⟨a,ha⟩ := recover (cast i) iz
    obtain ⟨b,hb⟩ := recover (cast j) jz
    have ne : a≠b := by
      intro e
      apply ij
      apply castI
      rw [ha,hb,e]
    have az : (pk a).weight=0 := by simpa only [ha,g0,SimplexLineWeight,Fin.addCases_left] using iz
    have bz : (pk b).weight=0 := by simpa only [hb,g0,SimplexLineWeight,Fin.addCases_left] using jz
    exact Or.inr (Or.inr ⟨a,b,ne,az,bz⟩)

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
