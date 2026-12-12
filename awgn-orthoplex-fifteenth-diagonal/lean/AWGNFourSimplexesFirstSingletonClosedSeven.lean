import AWGNFourSimplexesFirstSingletonToDisjointSeven
import AWGNFourSimplexesSecondSingletonDisjointActualSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem four_simplexes_first_singleton_closed_seven {m n a f : Nat} (b : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : (i : Fin 3)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bi : ∀ i,Function.Injective (B i))
    (ba : ∀ i j l,B i j≠A l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (Gd : CentroidBlock m) (gg : good Gd) (ga : ∀ i,Gd≠A i) (gb : ∀ i j,Gd≠B i j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (gz : ω Gd=0) (bz : ∀ i j,ω (B i j)=0)
    (az : ∀ j,ω (A j)=0)
    (lA : Fin (a+1)→R) (lAp : ∀ j,0<lA j) (lAz : coordinates (fun j=>v (A j)) lA=(fun _=>0))
    (Gpos : 0<dot (v Gd) (v Gd))
    (ti : CoordinateIndependent (fun j : Fin a=>v (A j.succ)))
    (tg : ∀ j : Fin a,dot (v (A j.succ)) (v Gd)=0)
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pz : p.weight=0) (ready : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v p)
    (c_initial : R) (cp : 0<c_initial) (cx : p.val=(fun j=> -(c_initial*v Gd j)))
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin 3)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j k,F i≠B j k) (fd : ∀ i,F i≠Gd)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+5)→Fin (n+7)→R) (HdI : CoordinateIndependent Hd)
    (D : Fin 2→CentroidBlock m) (dg : ∀ j,good (D j)) (dz : ∀ j,ω (D j)=0)
    (da : ∀ j i,D j≠A i) (dd : ∀ j,D j≠Gd) (db : ∀ r i j,D r≠B i j) (df : ∀ r i,D r≠F i)
    (bti : ∀ i,CoordinateIndependent (fun j : Fin (b i)=>v (B i j.succ)))
    (be : ∀ i (j : Fin (b i)) r,dot (v (B i j.succ)) (v (D r))=0)
    (beAll : ∀ i j r,dot (v (B i j)) (v (D r))=0)
    (bready : ∀ i,(pb i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good (B i)
      s K H Q S G fr v (pb i)))
    (tDAll : ∀ i j,dot (v (A i)) (v (D j))=0)
    (tD : ∀ (i : Fin a) j,dot (v (A i.succ)) (v (D j))=0)
    (gD : ∀ j,dot (v Gd) (v (D j))=0)
    (DI : CoordinateIndependent (fun j=>v (D j))) (di : Function.Injective D) (HDo : ∀ i j,dot (Hd i) (v (D j))=0)
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ i j,dot (v (D i)) (pb j).val≤0) (yD : ∀ i j,dot (v (D i)) (y j)≤0)
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j : Fin a,dot (v (A j.succ)) x=0)→
      dot (v Gd) x=0→(∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness 4 good Z F) := by
  classical
  intro inv iw iv
  rcases four_simplexes_first_singleton_to_disjoint_seven b W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai B bg bi ba bb Gd gg ga gb v ω gz bz az lA lAp lAz Gpos ti tg p pz ready c_initial cp cx
    pb l lp lz F fg fi fa fb fd y yL Hd HdI D dg dz da dd db df bti be beAll bready tDAll tD gD DI di HDo off
    xbH yH xbD yD normal iw iv with done|next
  · exact done
  obtain ⟨act,σ,ss,_head,h,x,_hm,_hL,_xL,_gL,sel,sz,c,c0,ce,⟨u,up⟩,split,other,fperp,one,stay⟩ := next
  let w := other_polar_label u
  have une : u≠w := Ne.symm (other_polar_label_ne u)
  have wz : c w=0 := by
    by_cases we : c w=0
    · exact we
    · have wp : 0<c w := by have h:=c0 w;grind only
      exact (une (one u w up wp)).elim
  have dw : dot (v (D u)) (v (D w))=0 := by rw [dot_comm];exact split w u wz up
  have xeq : Fin.cases x (fun j=>(pb j).val) sel=(fun j=> -(c u*v (D u) j)) := by
    apply Eq.trans ce
    funext j
    unfold coordinates
    have E : (fun i=>c i*v (D i) j)=(fun i=>if i=u then c u*v (D u) j else 0) := by
      funext i
      rcases two_polar_label_covers u i with rfl|h
      · rw [ite_eq_left rfl]
      · rw [show i=w from h,ite_eq_right (Ne.symm une),wz,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_single]
  have dp (i : Fin 2) : 0<dot (v (D i)) (v (D i)) := by
    have p₀ := AwgnFieldProjection.dot_self_nonneg (v (D i))
    apply Classical.byContradiction
    intro neg
    have pz : dot (v (D i)) (v (D i))=0 := by grind only
    let q : Fin 2→R := fun j=>if j=i then 1 else 0
    have Z l : finSum (fun j=>q j*v (D j) l)=0 := by
      have E : (fun j=>q j*v (D j) l)=(fun j=>if j=i then v (D i) l else 0) := by
        funext k
        by_cases hk : k=i
        · subst k; simp only [q,ite_true,Lean.Grind.Semiring.one_mul]
        · simp only [q,hk,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_single]
      exact AwgnFieldProjection.dot_self_eq_zero _ pz l
    have E := DI q Z i
    simp only [q,ite_true] at E
    grind only
  obtain ⟨j,rfl⟩ : ∃ j : Fin 3,sel=j.succ := by
    revert stay
    refine Fin.cases (motive:=fun i=>i≠0→∃ j : Fin 3,i=j.succ) (fun e=>(e rfl).elim) (fun j _=>⟨j,rfl⟩) sel
  exact four_simplexes_second_singleton_disjoint_actual_seven b W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai B bg bi ba bb Gd gg ga gb v ω gz bz az lA lAp lAz Gpos ti tg p pz c_initial cp cx
    pb l lp lz F fg fi fa fb fd y yL Hd HdI D dg dz da dd db df bti be beAll bready tDAll tD gD DI di HDo off
    xbH yH xbD yD j u w une dw (fun i ne=>other u up i.succ (fun e=>ne (Fin.succ_inj.mp e).symm))
    (fperp u up) dp normal iw iv act σ ss sz (c u) up xeq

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
