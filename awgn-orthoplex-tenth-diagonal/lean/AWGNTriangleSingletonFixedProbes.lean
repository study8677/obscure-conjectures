import AWGNRotatedTriangleSingletonSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent codeGram)

set_option maxHeartbeats 2600000 in
theorem triangle_singleton_fixed_probe_solve {d : Nat}
    (A : Nat→Fin 3→Fin d→R) (B : Nat→Fin d→R)
    (α u : Nat→Fin 3→R) (w z : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (up : ∀ t i,0<u t i) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (a : Fin 2→Fin d→R) (b m : Fin d→R) (c : R)
    (al : ∀ i : Fin 2,∀ j,RealConverges (fun t=>u t i.succ*A t i.succ j) (a i j))
    (bl : ∀ j,RealConverges (fun t=>z t*B t j) (b j))
    (ml : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (m j))
    (small : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0)
    (hi : CoordinateIndependent a) (bpos : 0<dot b b) (ba : ∀ i,dot b (a i)=0)
    (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat, ∃ θ : Nat→Fin 3→R, ∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/z (t+J)) c ∧
      (∀ t,finSum (θ t)=lam t) ∧
      (∀ t i,0<θ t i ∧ lam t*α (t+J) i≤2*θ t i ∧ θ t i≤2*lam t*α (t+J) i) ∧
      let E : Fin 3→Fin d→R := Fin.cases b a
      ∀ t j,dot (E j) (fun i=>coordinates (A (t+J)) (θ t) i+mu t*B (t+J) i)=0 := by
  let E : Fin 3→Fin d→R := Fin.cases b a
  let probe := fun v j=>dot (E j) v
  let A' := fun t i=>probe (A t i)
  let B' := fun t=>probe (B t)
  have sc (v : Fin d→R) (r : R) j : probe (fun i=>r*v i) j=r*probe v j := by
    unfold probe
    rw [dot_scale_right_real]
  have ad (x y : Fin d→R) j : probe (fun i=>x i+y i) j=probe x j+probe y j := by
    unfold probe
    rw [dot_comm,dot_add_left_real,dot_comm x,dot_comm y]
  have co (X : Fin 3→Fin d→R) (v : Fin 3→R) j :
      probe (coordinates X v) j=coordinates (fun i=>probe (X i)) v j := AwgnFieldProjection.dot_coordinates _ _ _
  have L {Z : Nat→Fin d→R} {v : Fin d→R} (h : ∀ j,RealConverges (fun t=>Z t j) (v j)) j :
      RealConverges (fun t=>probe (Z t) j) (probe v j) :=
    limit_dot _ _ _ _ (fun _=>limit_const _) h
  have al' i j : RealConverges (fun t=>u t i.succ*normalTail (A' t i.succ) j) (probe (a i) j) := by
    simpa only [sc,A',normalTail,show ∀ j : Fin 3,Fin.natAdd 0 j=j from fun j=>Fin.ext (by simp)] using L (al i) j
  have bl' j : RealConverges (fun t=>z t*normalTail (B' t) j) (probe b j) := by
    simpa only [sc,B',normalTail,show ∀ j : Fin 3,Fin.natAdd 0 j=j from fun j=>Fin.ext (by simp)] using L bl j
  have ml' j : RealConverges (fun t=>w t*normalTail (coordinates (A' t) (α t)) j) (probe m j) := by
    simpa only [sc,co,A',normalTail,show ∀ j : Fin 3,Fin.natAdd 0 j=j from fun j=>Fin.ext (by simp)] using L ml j
  have op j : probe m j= -(c*probe b j) := by
    have EQ : m=(fun j=>(-c)*b j) := by funext j;rw [opp];grind only
    rw [EQ,sc];grind only
  have Ei : CoordinateIndependent E := append_singleton_orthogonal_basis a b hi bpos ba
  have E' : (Fin.cases (probe b) (fun i=>probe (a i)))=(fun i j=>codeGram E j i) :=
    funext (fun i=>Fin.cases rfl (fun _=>rfl) i)
  have ci : CoordinateIndependent (Fin.cases (probe b) (fun i=>probe (a i))) := by
    rw [E']
    intro v hz i
    apply independent_gram_trivial E Ei v _ i
    intro j
    unfold AwgnFieldProjection.matVec
    have eq : (fun i=>codeGram E j i*v i)=(fun i=>v i*codeGram E j i) := by funext i;grind only
    rw [eq]
    exact hz j
  obtain ⟨J,δ,θ,r,dl,rp,rl,t0,tS,box,H⟩ := triangle_singleton_normal_solve (n:=0)
    (fun _ i=>Fin.elim0 i) (fun _ _ _ i=>Fin.elim0 i)
    A' B' (fun _ _ i=>Fin.elim0 i) (fun _ i=>Fin.elim0 i)
    α u w z ap up wp zp (fun i=>probe (a i)) (probe b) (probe m) c al' bl' ml' small ci cp op
  have shift (X : Nat→R) (x : R) (h : RealConverges X x) := convergence_after_common_tail X x h J
  have mass := triangle_adjusted_source_mass_limit (fun t=>α (t+J)) θ (fun t=>u (t+J)) δ (fun t=>w (t+J))
    (fun t=>am _) (fun t=>ap _) (fun t=>wp _) dl (fun i=>shift _ _ (small i)) t0 tS
  obtain ⟨pos,sum',dom,ratio⟩ := triangle_adjusted_convex_weights (fun t=>α (t+J)) θ (fun t=>w (t+J)) (fun t=>z (t+J)) r c
    (fun t=>ap _) (fun t=>am _) rp rl box mass
  let total := fun t=>finSum (θ t)+r t
  let Θ := fun t i=>θ t i/total t
  let lam := fun t=>finSum (θ t)/total t
  let mu := fun t=>r t/total t
  refine ⟨J,Θ,lam,mu,fun t=>⟨(pos t).2.1,(pos t).2.2.1,(pos t).2.2.2⟩,ratio,sum',dom,?_⟩
  intro Q t j
  change probe (fun i=>coordinates (A (t+J)) (Θ t) i+mu t*B (t+J) i) j=0
  rw [ad,sc,co]
  change coordinates (A' (t+J)) (Θ t) j+mu t*B' (t+J) j=0
  have den : total t≠0 := by have H:=(pos t).1;grind only
  have mW := AwgnFieldToolkit.div_mul_cancel (a:=r t) den
  have inv := AwgnFieldToolkit.div_mul_cancel (a:=1) den
  have E : Θ t=(fun i=>(1/total t)*θ t i) := by funext i;unfold Θ;grind only
  rw [E]
  have V : coordinates (A' (t+J)) (fun i=>(1/total t)*θ t i) j=
      (1/total t)*coordinates (A' (t+J)) (θ t) j := by
    unfold coordinates
    rw [←AwgnFieldProjection.finSum_scale]
    apply congrArg finSum
    funext i;grind only
  rw [V]
  have K := congrArg (fun y:R=>y*(1/total t)) (H t j)
  dsimp [mu] at *
  grind only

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
