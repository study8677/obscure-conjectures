import AWGNTwoHeadGuardCircuitSingleAbsorber
import AWGNFullNormalNegativeSpanCast
import AWGNCompactNormalCodimNoExtraGuards
import AWGNPreparedFamilyRelativeScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 36000000 in
theorem prepared_duo_full_guard_normal {m n d b e f : Nat} (ar : Fin 2→Nat)
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin 2)→Fin (ar i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin 2)→Fin (ar i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (D : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (dg : ∀ i,good (D i)) (fg : ∀ i,good (F i)) (da : ∀ i j k,D i≠A j k) (fa : ∀ i j k,F i≠A j k)
    (cap : ∀ t i j,i≠j→dot (Z t (Fin.addCases D F i)) (Z t (Fin.addCases D F j))≤K)
    (G : Fin e→Fin d→R) (GI : CoordinateIndependent G) (dim : e+b=d)
    (v : Fin b→Fin d→R) (DI : CoordinateIndependent v)
    (off : ∀ i j,i≠j→dot (v i) (v j)≤0) (Dv : ∀ i,∃ j,v i j≠0)
    (dL : ∀ i j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (D i)) 0*Z t (D i) j) (v i j))
    (dW : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (D i)) 0) 0)
    (X : Fin 2→Fin d→R) (Ω : Fin 2→R) (Y : Fin f→Fin d→R)
    (Xn : ∀ i,Ω i=0→∃ j,X i j≠0)
    (GX : ∀ i j,dot (G i) (X j)=0) (GD : ∀ i j,dot (G i) (v j)=0) (GY : ∀ i j,dot (G i) (Y j)=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (Y i j)) :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let res := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>res t i) 0
    (∀ i,RealConverges (fun t=>w t i) (Ω i)) →
    (∀ i j,RealConverges (fun t=>w t i*res t i j) (X i j)) →
    HasTargetDotEdges (f+2) (fun t=>Fin.addCases (U t)
      (fun i=>Z t (Fin.addCases D F i))) ∨
    ∃ (i : Fin 2) (u : Fin b→R),Ω i=0 ∧ (∀ k,0≤u k) ∧ (∃ k,0<u k) ∧
      X i=(fun j=> -(coordinates v u j)) ∧
      (∀ k,0<u k→∀ j,j≠i→dot (v k) (X j)=0) ∧
      (∀ k,0<u k→∀ j,dot (v k) (Y j)=0) ∧
      (∀ k j,0<u k→u j=0→dot (v k) (v j)=0) := by
  intro U res w wL xL
  let F0 : Fin (b+f)→CentroidBlock m := Fin.addCases D F
  have Fg i : good (F0 i) := Fin.addCases (motive:=fun i=>good (F0 i))
    (fun i=>by simpa only [F0,Fin.addCases_left] using dg i)
    (fun i=>by simpa only [F0,Fin.addCases_right] using fg i) i
  have Fa i j k : F0 i≠A j k := Fin.addCases (motive:=fun i=>F0 i≠A j k)
    (fun i=>by simpa only [F0,Fin.addCases_left] using da i j k)
    (fun i=>by simpa only [F0,Fin.addCases_right] using fa i j k) i
  let Raw : Nat→Fin (2+(b+f))→Fin d→R := fun t=>Fin.addCases (U t) (fun i=>Z t (F0 i))
  let Pr : Nat→Fin (2+(b+f))→Fin d→R := fun t=>Fin.addCases (res t) (fun i=>Z t (F0 i))
  have rel := prepared_block_family_relative_scores ar W Z o good s K S sp A ag aa α αp αm P F0 Fg Fa cap
  let len : e+b=d := dim
  let cv := fun (x : Fin d→R) (i : Fin (e+b))=>x (Fin.cast len i)
  have eqDot (x y : Fin d→R) : dot (cv x) (cv y)=dot x y := dot_cast_family len x y
  have back (j : Fin d) : Fin.cast len (Fin.cast len.symm j)=j := Fin.ext rfl
  let v0 : Fin (2+(b+f))→Fin d→R := Fin.addCases X (Fin.addCases v Y)
  let ω0 : Fin (2+(b+f))→R := Fin.addCases Ω (Fin.addCases (fun _ : Fin b=>0) (fun _ : Fin f=>1))
  let wi := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (D i)) 0
  let wt : Nat→Fin (2+(b+f))→R := fun t=>Fin.addCases (w t) (Fin.addCases (wi t) (fun _ : Fin f=>1))
  have oV u i : dot (G i) (v0 u)=0 :=
    Fin.addCases (motive:=fun u=>dot (G i) (v0 u)=0)
      (fun j=>by simpa only [v0,Fin.addCases_left] using GX i j)
      (Fin.addCases (motive:=fun u=>dot (G i) (v0 (Fin.natAdd 2 u))=0)
        (fun j=>by simpa only [v0,Fin.addCases_left,Fin.addCases_right] using GD i j)
        (fun j=>by simpa only [v0,Fin.addCases_right] using GY i j)) u
  let H (j : Fin 2) := Fin.castAdd (b+f) j
  let J (j : Fin b) := Fin.natAdd 2 (Fin.castAdd f j)
  let L (j : Fin f) := Fin.natAdd 2 (Fin.natAdd b j)
  have wp t u : 0<wt t u :=
    Fin.addCases (motive:=fun u=>0<wt t u)
      (fun i=>by simpa only [wt,Fin.addCases_left,w] using compact_weight_positive (fun _ : Fin 1=>res t i) 0)
      (Fin.addCases (motive:=fun u=>0<wt t (Fin.natAdd 2 u))
        (fun i=>by simpa only [wt,Fin.addCases_left,Fin.addCases_right,wi] using compact_weight_positive (fun _ : Fin 1=>Z t (D i)) 0)
        (fun _=>by simp only [wt,Fin.addCases_right];grind only)) u
  have nz u : ω0 u=0→∃ j,v0 u j≠0 :=
    Fin.addCases (motive:=fun u=>ω0 u=0→∃ j,v0 u j≠0)
      (fun i=>by simpa only [ω0,v0,Fin.addCases_left] using Xn i)
      (Fin.addCases (motive:=fun u=>ω0 (Fin.natAdd 2 u)=0→∃ j,v0 (Fin.natAdd 2 u) j≠0)
        (fun i _=>by simpa only [v0,Fin.addCases_left,Fin.addCases_right] using Dv i)
        (fun _ i=>by simp only [ω0,Fin.addCases_right] at i;grind only)) u
  have wlf u : RealConverges (fun t=>wt t u) (ω0 u) :=
    Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u) (ω0 u))
      (fun i=>by simpa only [wt,ω0,Fin.addCases_left] using wL i)
      (Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)) (ω0 (Fin.natAdd 2 u)))
        (fun i=>by simpa only [wt,ω0,Fin.addCases_left,Fin.addCases_right,wi] using dW i)
        (fun _=>by simpa only [wt,ω0,Fin.addCases_right] using limit_const (1:R))) u
  have vlf u j : RealConverges (fun t=>wt t u*Pr t u j) (v0 u j) :=
    Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t u*Pr t u j) (v0 u j))
      (fun i=>by simpa only [wt,Pr,v0,Fin.addCases_left] using xL i j)
      (Fin.addCases (motive:=fun u=>RealConverges (fun t=>wt t (Fin.natAdd 2 u)*Pr t (Fin.natAdd 2 u) j) (v0 (Fin.natAdd 2 u) j))
        (fun i=>by simpa only [wt,Pr,v0,Fin.addCases_left,Fin.addCases_right,wi,F0] using dL i j)
        (fun i=>by simpa only [wt,Pr,v0,Fin.addCases_right,F0,Lean.Grind.Semiring.one_mul] using yl i j)) u
  have xpol i k (hz : Ω i=0) : dot (v k) (X i)≤0 := by
    have ij : H i≠J k := by
      intro h
      have a := congrArg Fin.val h
      change i.val=2+k.val at a
      omega
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>res t i) (fun t=>Z t (D k))
      (fun t=>w t i) (fun t=>wi t k) K 0 0 (X i) (v k)
      (by simpa only [Raw,Pr,F0,H,J,Fin.addCases_left,Fin.addCases_right] using rel (H i) (J k) ij)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (hz ▸ wL i) (dW k) (by rw [AwgnFieldToolkit.zero_mul]) (xL i) (dL k)
  have span i (hz : Ω i=0) :=
    full_normal_negative_span_cast dim G v GI DI GD off (X i) (fun j=>GX j i) (fun j=>xpol i j hz)
  rcases compact_normal_codim_no_extra_guards (fun i=>cv (G i)) (independent_coordinate_cast dim G GI)
    (fun t i=>cv (Raw t i)) (fun t i=>cv (Pr t i)) K wt ω0 (fun i=>cv (v0 i))
    (fun u i=>by simpa only [eqDot] using oV u i) wp
    (fun u z=>let ⟨j,h⟩:=nz u z; ⟨Fin.cast len.symm j,by simpa only [cv,back] using h⟩)
    wlf (fun u j=>vlf u (Fin.cast len j))
    (fun i j ne=>by simpa only [eqDot] using rel i j ne)
    with win|⟨a,I,c,_lo,_hi,Ii,Iz,cp,cz,bas,orth,_last⟩
  · obtain ⟨M,m⟩ := win
    exact Or.inl ⟨M,by simpa only [eqDot,show 2+(b+f)-b=f+2 by omega] using m⟩
  · have c' : coordinates (fun i=>v0 (I i)) c=(fun _=>0) := by
      funext j
      have h := congrFun cz (Fin.cast len.symm j)
      simpa only [coordinates,cv,back] using h
    have b' i : CoordinateIndependent (fun k=>v0 (I (omitFamilyIndex i k))) := by
      intro a h j
      exact bas i a (fun k=>h (Fin.cast len k)) j
    have o' j (out : ∀ i,I i≠j) k : dot (v0 (I k)) (v0 j)=0 := by simpa only [eqDot] using orth j out k
    exact Or.inr (two_head_guard_circuit_single_absorber_of_spans X v Y Ω DI span Xn I Ii c cp Iz c' b' o')

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
