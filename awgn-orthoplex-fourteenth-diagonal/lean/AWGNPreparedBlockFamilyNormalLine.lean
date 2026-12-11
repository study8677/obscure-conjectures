import AWGNPreparedFamilyRelativeScores
import AWGNTargetDotEdgesInjectiveLift
import AWGNPostMergeRankOneAllRoutesSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 12000000 in
theorem prepared_block_family_normal_line_routes {m n k f : Nat} (a : Fin (k+1)→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (Z : Nat→CentroidBlock m→Fin (n+6)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R) (sp : ∀ t,0<s t)
    (A : (i : Fin (k+1))→Fin (a i)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin (k+1))→Fin (a i)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j u,F i≠A j u)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (W0 : Fin n→Fin (n+6)→R) (E : Fin 5→Fin (n+6)→R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E)
    (WE : ∀ i j,dot (W0 i) (E j)=0)
    (Ω : Fin (k+1)→R) (x : Fin (k+1)→Fin (n+6)→R)
    (mass : ∀ i,Ω i+coordSize (x i)=1)
    (xW : ∀ i j,dot (W0 j) (x i)=0) (yW : ∀ i j,dot (W0 j) (y i)=0)
    (xE : ∀ i j,dot (E j) (x i)=0) (yE : ∀ i j,dot (E j) (y i)=0)
    (kf : 0<k+f) :
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    let Rf := fun t i=>orthogonalResidual (fun j=>W t ((P i).p j)) ((P i).hp t) (U t i)
    let wt := fun t i=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0
    (∀ i,RealConverges (fun t=>wt t i) (Ω i)) →
    (∀ i j,RealConverges (fun t=>wt t i*Rf t i j) (x i j)) →
    let Raw := fun t=>Fin.addCases (U t) (fun j=>Z t (F j))
    HasTargetDotEdges (k+f) Raw ∨
    ∃ (i j : Fin (k+1)),i≠j ∧ Ω i=0 ∧ Ω j=0 ∧
      (∃ c:R,0<c ∧ ∀ a,x i a+c*x j a=0) ∧
      RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (Rf t i) (Rf t j)) K ∧
      (∀ r,r≠i→r≠j→0<Ω r ∧ x r=(fun _=>0) ∧ ∀ a,RealConverges (fun t=>Rf t r a) 0) ∧
      (∀ u,y u=(fun _=>0) ∧ ∀ a,RealConverges (fun t=>Z t (F u) a) 0) := by
  intro U Rf wt wL xL Raw
  let Pr : Nat→Fin ((k+1)+f)→Fin (n+6)→R := fun t=>Fin.addCases (Rf t) (fun j=>Z t (F j))
  let V : Fin ((k+1)+f)→Fin (n+6)→R := Fin.addCases x y
  let g : Fin ((k+1)+f)→R := Fin.addCases Ω (fun _ : Fin f=>(1:R))
  let sv : Nat→Fin ((k+1)+f)→R := fun t=>Fin.addCases (wt t) (fun _ : Fin f=>(1:R))
  let cast := Fin.cast (show (k+f)+1=(k+1)+f by omega)
  have ci : Function.Injective cast := fun u v e=>Fin.ext (congrArg (fun x : Fin ((k+1)+f)=>x.val) e)
  have csu (u : Fin ((k+1)+f)) : ∃ a,cast a=u := ⟨Fin.cast (show (k+1)+f=(k+f)+1 by omega) u,Fin.ext rfl⟩
  have sP t u : 0<sv t u := Fin.addCases (motive:=fun u=>0<sv t u)
    (fun i=>by simpa only [sv,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>Rf t i) 0)
    (fun i=>by simp only [sv,Fin.addCases_right];grind only) u
  have g0 u : 0≤g u := Fin.addCases (motive:=fun u=>0≤g u)
    (fun i=>by
      have ge : 0≤Ω i := limit_preserves_le _ _ _ _ (limit_const 0) (wL i)
        ⟨0,fun t _=>le_of_lt (compact_weight_positive _ _)⟩
      simpa only [g,Fin.addCases_left] using ge)
    (fun i=>by simp only [g,Fin.addCases_right];grind only) u
  have nz u : g u=0→∃ j,V u j≠0 := by
    refine Fin.addCases (motive:=fun u=>g u=0→∃ j,V u j≠0) ?_ ?_ u
    · intro i iz
      have iz : Ω i=0 := by simpa only [g,Fin.addCases_left] using iz
      simp only [V,Fin.addCases_left]
      apply Classical.byContradiction
      intro no
      have z : x i=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun ne=>no ⟨a,ne⟩))
      have M := mass i
      rw [iz,z] at M
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at M
      grind only
    · intro i z
      have z : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
      grind only
  have vw u j : dot (W0 j) (V u)=0 := Fin.addCases (motive:=fun u=>dot (W0 j) (V u)=0)
    (fun i=>by simpa only [V,Fin.addCases_left] using xW i j) (fun i=>by simpa only [V,Fin.addCases_right] using yW i j) u
  have ve u j : dot (E j) (V u)=0 := Fin.addCases (motive:=fun u=>dot (E j) (V u)=0)
    (fun i=>by simpa only [V,Fin.addCases_left] using xE i j) (fun i=>by simpa only [V,Fin.addCases_right] using yE i j) u
  have wg u : RealConverges (fun t=>sv t u) (g u) :=
    Fin.addCases (motive:=fun u=>RealConverges (fun t=>sv t u) (g u))
      (fun i=>by simpa only [sv,g,Fin.addCases_left] using wL i)
      (fun i=>by simpa only [sv,g,Fin.addCases_right] using limit_const (1:R)) u
  have vp u j : RealConverges (fun t=>sv t u*Pr t u j) (V u j) :=
    Fin.addCases (motive:=fun u=>RealConverges (fun t=>sv t u*Pr t u j) (V u j))
      (fun i=>by simpa only [sv,Pr,V,Fin.addCases_left] using xL i j)
      (fun i=>by simpa only [sv,Pr,V,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using yL i j) u
  have rel := prepared_block_family_relative_scores a W Z o good s K S sp A ag aa α αp αm P F fg fa cap
  rcases post_merge_rank_one_all_routes_six (fun t u=>Raw t (cast u)) (fun t u=>Pr t (cast u)) K
    (fun t u=>sv t (cast u)) (fun u=>g (cast u)) (fun u=>V (cast u)) W0 E WI EI WE
    (fun u=>vw (cast u)) (fun u=>ve (cast u)) kf (fun t u=>sP t (cast u)) (fun u=>g0 (cast u))
    (fun u=>nz (cast u)) (fun u=>wg (cast u)) (fun u=>vp (cast u))
    (fun u v ne=>rel (cast u) (cast v) (fun e=>ne (ci e))) with done|⟨i,j,ij,iz,jz,rr,other⟩
  · exact Or.inl (target_dot_edges_injective_lift Raw cast ci done)
  have kind u : g u=0→∃ i,u=Fin.castAdd f i := by
    refine Fin.addCases (motive:=fun u=>g u=0→∃ i,u=Fin.castAdd f i) ?_ ?_ u
    · exact fun i _=>⟨i,rfl⟩
    · intro i z
      have e : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
      grind only
  obtain ⟨a,ai⟩ := kind (cast i) iz
  obtain ⟨b,bi⟩ := kind (cast j) jz
  have ab : a≠b := fun e=>ij (ci (ai.trans ((congrArg (Fin.castAdd f) e).trans bi.symm)))
  have leftover u (ua : u≠cast i) (ub : u≠cast j) : 0<g u ∧ V u=(fun _=>0) := by
    obtain ⟨v,rfl⟩ := csu u
    exact other v (fun e=>ua (congrArg cast e)) (fun e=>ub (congrArg cast e))
  refine Or.inr ⟨a,b,ab,?_,?_,?_,?_,?_,?_⟩
  · simpa only [ai,g,Fin.addCases_left] using iz
  · simpa only [bi,g,Fin.addCases_left] using jz
  · simpa only [ai,bi,V,Fin.addCases_left] using rr
  · have hne : Fin.castAdd f a≠Fin.castAdd f b := fun e=>ab (Fin.ext (congrArg (fun j : Fin ((k+1)+f)=>j.val) e))
    simpa only [Raw,Pr,Fin.addCases_left] using rel _ _ hne
  · intro u ua ub
    have v := leftover (Fin.castAdd f u) (fun e=>ua (Fin.ext (congrArg (fun j : Fin ((k+1)+f)=>j.val) (e.trans ai))))
      (fun e=>ub (Fin.ext (congrArg (fun j : Fin ((k+1)+f)=>j.val) (e.trans bi))))
    have p : 0<Ω u := by simpa only [g,Fin.addCases_left] using v.1
    have z : x u=(fun _=>0) := by simpa only [V,Fin.addCases_left] using v.2
    refine ⟨p,z,fun j=>?_⟩
    have h := recovery_limit_when_weight_positive _ _ _ _ p (wL u) (xL u j)
    have d : x u j/Ω u=0 := by rw [congrFun z j];grind only
    rwa [d] at h
  · intro u
    have ne (j : Fin (k+1)) : Fin.natAdd (k+1) u≠Fin.castAdd f j := by
      intro e
      have e' := congrArg Fin.val e
      change k+1+u.val=j.val at e'
      have hj := j.isLt
      omega
    have z : y u=(fun _=>0) := by
      simpa only [V,Fin.addCases_right] using (leftover (Fin.natAdd (k+1) u)
        (fun e=>ne a (e.trans ai)) (fun e=>ne b (e.trans bi))).2
    exact ⟨z,fun a=>by rw [←congrFun z a];exact yL u a⟩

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
