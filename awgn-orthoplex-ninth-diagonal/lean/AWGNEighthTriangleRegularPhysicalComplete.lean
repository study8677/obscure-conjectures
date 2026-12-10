import AWGNTriangleRegularProperRoute

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt le_refl)
open AwgnBisection (StrictSteps)

private theorem triangle_zero_pad {a b d : Nat} (A : Fin a→Fin d→R) (B : Fin b→Fin d→R)
    (α : Fin a→R) (ap : ∀ i,0≤α i) (am : finSum α=1) :
    ∃ θ : Fin (a+b)→R,(∀ i,0≤θ i) ∧ finSum θ=1 ∧ coordinates (joinVectors A B) θ=coordinates A α := by
  let L := fun i : Fin a=>Fin.castAdd b i
  let θ := extendRegularWeight L α
  have Li : Function.Injective L := fun _ _ h=>Fin.ext (congrArg (fun z : Fin (a+b)=>z.val) h)
  have θ0 i : 0≤θ i := by
    classical
    by_cases he : ∃ j,L j=i
    · obtain ⟨j,rfl⟩ := he
      dsimp only [θ]
      rw [extend_regular_weight_at_active _ Li]
      exact ap j
    · have hz : ∀ j,L j≠i := fun j h=>he ⟨j,h⟩
      dsimp only [θ]
      rw [extend_regular_weight_at_inactive _ _ _ hz]
      exact le_refl
  have θ1 : finSum θ=1 := by
    have He := extend_regular_weight_coordinates (d:=1) L α (fun _ _=>1)
    have V := congrFun He 0
    have Q : finSum θ=finSum α := by simpa only [θ,coordinates,Lean.Grind.Semiring.mul_one] using V
    exact Q.trans am
  exact ⟨θ,θ0,θ1,by simpa only [θ,L,joinVectors,Fin.addCases_left] using
    extend_regular_weight_coordinates L α (joinVectors A B)⟩

set_option maxHeartbeats 16000000 in
theorem eighth_triangle_two_regular_four_normal_edges {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m) (F : Fin (k+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ins : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (cover : ∀ i,(∀ j,o i≠Fin.addCases A B j)→∃ j,o i=F j)
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (sL : RealConverges s 0) (K0 : 0≤K)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (EI : CoordinateIndependent (fun i : Fin 2=>v (A i.succ)))
    (ab : ∀ i j,dot (v (A i)) (v (B j))=0)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0)
    (VI : CoordinateIndependent (fun i=>v (B i))) (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (f : Fin (k+1)→Fin (n+4)→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ θ : Nat→Fin 5→R,
      (∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (k+2) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ t) (Fin.addCases A B j)) (θ t)) (fun i=>Z (τ t) (F i))) := by
  classical
  intro inv wl vL
  obtain ⟨τ,ts,α,ap,am,route⟩ := eighth_triangle_regular_first_dispatch W W0 WL Z o good A B F
    ag bg fg ba fa fb v ω s K H Q S G fr l lp lm lz aff EI ab az bz VI off f fL wl vL
  rcases route with done|⟨r,p,hp,lam,LA,x,c,LA0,major,shr,lamP,ll,dp,de,xn,qL,xL,xp,c0,anti,sep,recv,rel⟩
  · have T t := triangle_zero_pad (fun i=>Z (τ t) (A i)) (fun i=>Z (τ t) (B i)) (α t)
      (fun i=>le_of_lt (ap t i)) (am t)
    let θ := fun t=>Classical.choose (T t)
    refine ⟨τ,ts,θ,(fun t=>(Classical.choose_spec (T t)).1),
      (fun t=>(Classical.choose_spec (T t)).2.1),?_⟩
    have Eq t : coordinates (fun i=>Z (τ t) (Fin.addCases (motive:=fun _=>CentroidBlock m) A B i)) (θ t)=
        coordinates (fun i=>Z (τ t) (A i)) (α t) := by
      have J : (fun i=>Z (τ t) (Fin.addCases (motive:=fun _=>CentroidBlock m) A B i))=
          joinVectors (fun i=>Z (τ t) (A i)) (fun i=>Z (τ t) (B i)) := by
        funext i
        refine Fin.addCases (motive:=fun i=>Z (τ t) (Fin.addCases (motive:=fun _=>CentroidBlock m) A B i) = joinVectors (fun i=>Z (τ t) (A i)) (fun i=>Z (τ t) (B i)) i) ?_ ?_ i
        · intro a;simp only [Fin.addCases_left,joinVectors]
        · intro b;simp only [Fin.addCases_right,joinVectors]
      rw [J]
      exact (Classical.choose_spec (T t)).2.2
    simpa only [Eq] using done
  · let TT := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h τ ts
    let FR := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
    have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
    have fW i j : dot (W0 i) (f j)=0 := geom.2.2 _ (fg j) _ (fL j) i
    have N D (dg : good D) i : dot (W0 i) (v D)=0 :=
      geom.2.1 D dg _ (fun t=>inv t D) (fun t=>le_of_lt (compact_weight_positive _ _))
        (fun t=>compact_weight_profile_mass _ _) (vL D dg) i
    have fE (i : Fin 2) j : dot (v (A i.succ)) (f j)=0 := by
      apply positive_dependency_polar_is_orthogonal (fun i=>v (A i)) l lp lz (f j)
      intro a
      exact projected_polar_from_diverging_anchor (fun t=>Z t (A a)) (fun t=>Z t (F j))
        (fun t=>inv t (A a)) _ _ K (fun t=>le_of_lt (compact_weight_positive _ _))
        (by simpa only [az] using wl _ (ag a)) (vL _ (ag a)) (fL j)
        (fun t=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (ag a) (fg j) (Ne.symm (fa j a)))
    let E := fun i : Fin 2=>v (A i.succ)
    let V := fun i=>v (B i)
    let Head := joinVectors E V
    have fd i j : F i≠Fin.addCases (motive:=fun _=>CentroidBlock m) A B j :=
      Fin.addCases (motive:=fun j=>F i≠Fin.addCases (motive:=fun _=>CentroidBlock m) A B j)
        (fun a=>by simpa only [Fin.addCases_left] using fa i a) (fun b=>by simpa only [Fin.addCases_right] using fb i b) j
    let den := fun t=>finSum (fun i=>lam t i*inv (τ t) (A i))
    have BZ i : RealConverges (fun t=>inv (τ t) (B i)) 0 := by simpa only [bz] using TT _ _ (wl _ (bg i))
    by_cases cp : ∀ i,0<c i
    · have HI : CoordinateIndependent Head :=
        AwgnFieldProjection.independent_orthogonal_join _ _ EI VI (fun i j=>ab i.succ j)
      have HW i j : dot (W0 i) (Head j)=0 :=
        Fin.addCases (motive:=fun j=>dot (W0 i) (Head j)=0)
          (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using N _ (ag a.succ) i)
          (fun b=>by simpa only [Head,joinVectors,Fin.addCases_right] using N _ (bg b) i) j
      have HF i j : dot (Head i) (f j)=0 :=
        Fin.addCases (motive:=fun i=>dot (Head i) (f j)=0)
          (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using fE a j)
          (fun b=>by simpa only [Head,joinVectors,Fin.addCases_right] using recv b (cp b) j) i
      obtain ⟨σ,ss,θ,pθ,mθ,out⟩ := triangle_regular_full_activation (fun t=>W (τ t)) W0 geom.1
        (fun i j=>TT _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G FR K0
        (fun t=>sp _) (TT _ _ sL) p hp A B ag bg ins F f fg fd cover (fun i j=>TT _ _ (fL i j)) fW
        α lam den LA ap am LA0 major shr dp v x l lp ll lamP lm lz xp xn c cp anti HI HW HF de
        (fun i j=>TT _ _ (vL _ (ag i) j)) (fun i j=>TT _ _ (vL _ (bg i) j)) BZ qL xL rel
      exact ⟨(fun t=>τ (σ t)),strict_steps_compose_sequences τ σ ts ss,θ,pθ,mθ,out⟩
    · have cz : ∃ i,c i=0 := by
        by_cases hz : ∃ i,c i=0
        · exact hz
        · exact False.elim (cp (fun i=>by have h:=c0 i;have ne : c i≠0 := fun e=>hz ⟨i,e⟩;grind only))
      obtain ⟨σ,ss,θ,pθ,mθ,out⟩ := triangle_regular_proper_activation (fun t=>W (τ t)) W0 geom.1
        (fun i j=>TT _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G FR K0
        (fun t=>sp _) (TT _ _ sL) p hp A B ag bg ins F f fg fd cover (fun i j=>TT _ _ (fL i j)) fW
        α lam den LA ap am LA0 major shr dp v x l lp ll lamP lm lz xp xn c c0 cz anti EI VI
        (fun i j=>N _ (ag j.succ) i) (fun i j=>N _ (bg j) i) (fun i j=>ab i.succ j) fE sep recv de
        (fun i j=>TT _ _ (vL _ (ag i) j)) (fun i j=>TT _ _ (vL _ (bg i) j)) BZ qL xL rel
      exact ⟨(fun t=>τ (σ t)),strict_steps_compose_sequences τ σ ts ss,θ,pθ,mθ,out⟩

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
