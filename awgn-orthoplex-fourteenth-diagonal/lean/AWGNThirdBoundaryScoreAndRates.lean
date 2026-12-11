import AWGNThirdBoundaryDeficitRates
import AWGNInteriorPhysicalUnionBalance
import AWGNThirdBoundaryInheritedRoom
import AWGNThirdPhysicalScoreBalance
import AWGNGeneralMacroDeficitLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 1600000 in
/-- Once the old three-source macro is projected on the enlarged union,
its strictly slower rate supports the last positive physical balance.
All four ordered score-gap budgets are produced for the same weights. -/
theorem third_boundary_score_and_rates {d : Nat}
    (A : Nat→Fin 3→Fin d→R) (D : Nat→Fin d→R)
    (A' B' : Nat→Fin 2→Fin d→R) (Pold Pnew Re Rp Rq : Nat→Fin d→R)
    (θ α u uz : Nat→Fin 2→R) (γ : Nat→Fin 3→R) (r w w2 s a : Nat→R) (K c cA c2 : R)
    (e p q : Fin d→R) (vA : Fin 2→Fin d→R)
    (wp : ∀ t,0<w t) (w2p : ∀ t,0<w2 t) (rp : ∀ t,0<r t)
    (thp : ∀ t i,0<θ t i) (ap : ∀ t i,0<α t i) (up : ∀ t i,0<u t i) (uzp : ∀ t i,0<uz t i)
    (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (θb : ∀ t i,α t i/2≤θ t i)
    (γA : ∀ t i,γ t (Fin.castAdd 1 i)*(1+r t)=θ t i) (γB : ∀ t,γ t 2*(1+r t)=r t)
    (cP : 0<c) (_cAp : 0<cA) (c2p : 0<c2) (vM : ∃ j,(-(c2*q j))≠0)
    (ep : dot e p=0) (eq : dot e q=0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (aP : 0<dot e (vA 0)) (aN : dot e (vA 1)<0)
    (aOp : ∀ i,dot p (vA i)=0) (aOq : ∀ i,dot q (vA i)=0)
    (eL : ∀ j,RealConverges (fun t=>Re t j) (e j))
    (pL : ∀ j,RealConverges (fun t=>Rp t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (q j))
    (aL : ∀ i j,RealConverges (fun t=>u t i*A' t i j) (vA i j))
    (bL : ∀ i j,RealConverges (fun t=>uz t i*B' t i j) (Fin.cases p (fun _ : Fin 1=>q) i j))
    (w2L : RealConverges w2 0) (uDL : RealConverges (fun t=>uz t 1) 0)
    (PoldL : ∀ j,RealConverges (fun t=>w2 t*Pold t j) (-(c2*q j)))
    (PnewL : ∀ j,RealConverges (fun t=>w2 t*Pnew t j) (-(c2*q j)))
    (Pdef : ∀ t j,(1+r t)*Pnew t j=θ t 0*A' t 0 j+θ t 1*A' t 1 j+r t*B' t 0 j)
    (drop : ∀ j,RealConverges (fun t=>w t*(1+r t)*Pold t j) 0)
    (DL : ∀ j,RealConverges (fun t=>uz t 1*D t j) (q j))
    (rL : RealConverges (fun t=>w t*r t/uz t 0) c)
    (s0 : ∀ t,0≤s t) (sA : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (sB : RealConverges (fun t=>s t/uz t 0) 0) (sD : RealConverges (fun t=>s t/uz t 1) 0)
    (buf : ∀ i,∃ N,∀ t,N≤t→1≤w t*(dot (Re t) (A' t 0)-dot (Re t) (A' t 1))*α t i)
    (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (cap : ∀ t i j,i≠j→dot (boundarySources (A t) (D t) i) (boundarySources (A t) (D t) j)≤K)
    (oldL : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*γ t j/γ t i) 0)
    (err : ∀ t,realAbs (dot (coordinates (A t) (γ t)) (D t)-dot (Pold t) (D t))≤
      a t*(K-dot (coordinates (A t) (γ t)) (D t))) :
    ∃ J : Nat,∃ g : Nat→Fin 4→R,
      (∀ t i,0<g t i) ∧ (∀ t,finSum (g t)=1) ∧
      (∀ t i,referenceScore (threeScoreTests (Re (t+J)) (Rp (t+J)) (Rq (t+J)))
        (coordinates (fourSource (A' (t+J)) (B' (t+J))) (g t)) i=0) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit
        (boundarySources (A (t+J)) (D (t+J))) K i j*g t j/g t i) 0) := by
  let μ := fun t=>w2 t/(1+r t)
  have pos t : 0<1+r t := by have H:=rp t;grind only
  have μp t : 0<μ t := by
    have T := mul_pos (w2p t) (inverse_positive_of_positive _ (pos t))
    dsimp [μ];grind only
  have μEq t : μ t*(1+r t)=w2 t := AwgnFieldToolkit.div_mul_cancel (by have H:=pos t;grind only)
  have sθ i := relative_half_weight_keeps_small_rate s w (fun t=>α t i) (fun t=>θ t i)
    s0 wp (fun t=>ap t i) (fun t=>thp t i) (fun t=>θb t i) (sA i)
  obtain ⟨room,sΘ,sR⟩ := third_balance_scale_room_after_second_macro Pold (fun j=> -(c2*q j)) s w r w2
    (fun t=>uz t 0) θ c vM cP wp rp w2p (fun t=>uzp t 0) thp PoldL drop sθ sB rL
  have small0 := third_boundary_prior_exterior_correction_small w μ r (fun t=>uz t 0) c cP
    wp μp rp (fun t=>uzp t 0) room rL
  have buf2 i := third_boundary_inherited_first_buffer w μ
    (fun t=>dot (Re t) (A' t 0)-dot (Re t) (A' t 1)) (fun t=>α t i) (fun t=>θ t i)
    wp μp (fun t=>ap t i) (fun t=>θb t i) room (buf i)
  let P := fun t j=>(1+r t)*Pnew t j
  have P_L j : RealConverges (fun t=>μ t*P t j) (-(c2*q j)) := by
    have E : (fun t=>μ t*P t j)=(fun t=>w2 t*Pnew t j) := by
      funext t
      unfold P
      rw [←μEq]
      grind only
    rw [E]
    exact PnewL j
  obtain ⟨J,θ',newRates,θ'B,r'B,pos',RL,three⟩ := boundary_third_macro_three_score_balance
    A' B' P Re Rp Rq e p q (fun j=> -(c2*q j)) θ u uz μ r c2 vA
    thp rp up uzp μp eL pL qL aL bL P_L Pdef aP aN aOp aOq ep eq det c2p (fun _=>rfl) small0 buf2
  let new := fun t=>fourSource (θ' t) (newRates t)
  let g := fun t=>normalizedWeights (new t)
  have pNew t i : 0<new t i :=
    Fin.addCases (m:=2) (n:=2) (fun i=>by simpa only [new,fourSource_left] using (pos' t i).1)
      (fun i=>by simpa only [new,fourSource_right] using (pos' t i).2) i
  have sumP t : 0<finSum (new t) := positive_weight_mass _ (by omega) (pNew t)
  have gP t i : 0<g t i := by
    have T := mul_pos (pNew t i) (inverse_positive_of_positive _ (sumP t))
    dsimp [g,normalizedWeights]
    grind only
  have gEq t i : g t i*finSum (new t)=new t i :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=sumP t;grind only)
  refine ⟨J,g,gP,fun t=>normalized_weights_mass_one _ (sumP t),?_,?_⟩
  · intro t i
    let TT := threeScoreTests (Re (t+J)) (Rp (t+J)) (Rq (t+J))
    let V := fourSource (A' (t+J)) (B' (t+J))
    have Q : coordinates V (new t)=(fun j=>finSum (new t)*coordinates V (g t) j) := by
      funext j
      unfold coordinates
      rw [←AwgnFieldProjection.finSum_scale]
      have D : (fun i=>finSum (new t)*(g t i*V i j))=(fun i=>new t i*V i j) := by
        funext i;have H:=gEq t i;grind only
      rw [D]
    have Z : dot (TT i) (coordinates V (new t))=0 := by
      unfold V new
      rw [dot_four_source_mix]
      exact three t (t+J) i rfl
    rw [Q,dot_scale_right_real] at Z
    change dot (TT i) (coordinates V (g t))=0
    by_cases h : dot (TT i) (coordinates V (g t))=0
    · exact h
    · by_cases p : 0<dot (TT i) (coordinates V (g t))
      · have I := mul_pos (sumP t) p;grind only
      · have I := mul_pos (sumP t) (show 0< -(dot (TT i) (coordinates V (g t))) by grind only);grind only
  · let old := fun t=>pairExteriorSources (θ (t+J)) (fun _ : Fin 1=>r (t+J))
    let adj := fun t=>pairExteriorSources (θ' t) (fun _ : Fin 1=>newRates t 0)
    have go (t : Nat) (i : Fin 3) : γ (t+J) i*(1+r (t+J))=old t i := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [old,pairExteriorSources_left] using γA (t+J) i
      · have I : Fin.natAdd 2 i=(2:Fin 3) := Fin.ext (by change 2+i.val=2;have B:=i.isLt;omega)
        change γ (t+J) (Fin.natAdd 2 i)*(1+r (t+J))=pairExteriorSources (θ (t+J)) (fun _ : Fin 1=>r (t+J)) (Fin.natAdd 2 i)
        rw [pairExteriorSources_right,I]
        exact γB (t+J)
    have total t : finSum (old t)=1+r (t+J) := by
      have E : old t=(fun i=>(1+r (t+J))*γ (t+J) i) := by
        funext i
        have H := go t i
        grind only
      rw [E,AwgnFieldProjection.finSum_scale,γm,Lean.Grind.Semiring.mul_one]
    have Opos t i : 0<old t i := by
      rw [←go]
      exact mul_pos (γp _ _) (pos _)
    have Apos t i : 0<adj t i := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [adj,pairExteriorSources_left] using (pos' t i).1
      · simpa only [adj,pairExteriorSources_right] using (pos' t (0:Fin 2)).2
    have compare t i : old t i/2≤adj t i ∧ adj t i≤2*old t i := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [old,adj,pairExteriorSources_left] using θ'B t i
      · simpa only [old,adj,pairExteriorSources_right] using r'B t
    have SL i : RealConverges (fun t=>s (t+J)/(μ (t+J)*old t i)) 0 := by
      refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
      · simpa only [old,pairExteriorSources_left] using convergence_after_common_tail _ _ (sΘ i) J
      · simpa only [old,pairExteriorSources_right] using convergence_after_common_tail _ _ sR J
    have cap' t i : dot (A t i) (D t)≤K := by
      have NE : Fin.castAdd 1 i≠(3:Fin 4) := by
        intro h
        have Q:=congrArg (fun i:Fin 4=>i.val) h
        change i.val=3 at Q
        omega
      have last : (3:Fin 4)=Fin.natAdd 3 (0:Fin 1) := rfl
      have H := cap t _ _ NE
      rw [last] at H
      simpa only [boundarySources_old,boundarySources_new] using H
    have Ucap t : dot (coordinates (A t) (γ t)) (D t)≤K :=
      centroid_dot_cap _ _ _ K (γm t) (fun i=>le_of_lt (γp t i)) (cap' t)
    have Gap := macro_deficit_product_limit_general (fun t=>coordinates (A t) (γ t)) Pold D w2 (fun t=>uz t 1)
      a K (fun j=> -(c2*q j)) q w2L uDL (fun t=>le_of_lt (w2p t)) (fun t=>le_of_lt (uzp t 1)) al a0
      PoldL DL Ucap err
    have gap i : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→μ (t+J)*old t i*uz (t+J) 1*(K-dot (A (t+J) i) (D (t+J)))≤C := by
      obtain ⟨N,H⟩ := Gap 1 (by grind only)
      let C := realAbs (-(dot (fun j=> -(c2*q j)) q))+1
      have C0 : 0≤C := by have B:=(realAbs_bounds (-(dot (fun j=> -(c2*q j)) q))).1;dsimp [C];grind only
      refine ⟨C,C0,N,fun t nt=>?_⟩
      let n := t+J
      let G := fun j=>K-dot (A n j) (D n)
      have GN j : 0≤G j := by have H:=cap' n j;dsimp [G];grind only
      have S := finite_sum_entry_le (fun j=>γ n j*G j) (fun j=>mul_nonneg (le_of_lt (γp n j)) (GN j)) i
      have Eq : finSum (fun j=>γ n j*G j)=K-dot (coordinates (A n) (γ n)) (D n) := by
        rw [dot_comm,AwgnFieldProjection.dot_coordinates]
        have E : (fun j=>γ n j*G j)=(fun j=>K*γ n j-γ n j*dot (D n) (A n j)) := by funext j;unfold G;rw [dot_comm];grind only
        rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,γm,Lean.Grind.Semiring.mul_one]
      rw [Eq] at S
      have B := mul_le_mul_of_nonneg_left S (mul_nonneg (le_of_lt (w2p n)) (le_of_lt (uzp n 1)))
      have Q := (H n (by dsimp [n];omega)).1
      have BB := (realAbs_bounds (-(dot (fun j=> -(c2*q j)) q))).2.2
      have yy := go t i
      have zz := μEq n
      have E : μ n*old t i=w2 n*γ n i := by
        calc
          _=μ n*(γ n i*(1+r n)) := by rw [←yy]
          _=(μ n*(1+r n))*γ n i := by grind only
          _=_ := by rw [zz]
      dsimp [G] at B
      change μ n*old t i*uz n 1*(K-dot (A n i) (D n))≤C
      rw [E]
      have Upper : w2 n*uz n 1*(K-dot (coordinates (A n) (γ n)) (D n))≤C := by
        dsimp only at Q
        dsimp [C]
        grind only
      apply AwgnFieldToolkit.le_trans _ Upper
      have LL : w2 n*γ n i*uz n 1*(K-dot (A n i) (D n))=
          w2 n*uz n 1*(γ n i*(K-dot (A n i) (D n))) := by grind only
      rw [LL]
      exact B
    have rates := third_boundary_ordered_gap_rates (fun t=>A (t+J)) (fun t=>D (t+J)) old adj
      (fun t=>γ (t+J)) (fun t=>newRates t 1) (fun t=>uz (t+J) 1) (fun t=>μ (t+J)) (fun t=>s (t+J)) K
      Opos Apos (fun t=>γp _) (fun t=>(pos' t (1:Fin 2)).2) (fun t=>uzp _ _) (fun t=>μp _)
      (fun t i=>by rw [total];exact go t i) compare (fun t=>cap _)
      (fun i j=>convergence_after_common_tail _ _ (oldL i j) J) SL
      (convergence_after_common_tail _ _ sD J) c2 c2p RL gap
    have split t : boundarySources (adj t) (newRates t 1)=new t := by
      funext i
      refine Fin.addCases (m:=3) (n:=1) (fun i=>?_) (fun i=>?_) i
      · rw [boundarySources_old]
        refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun j=>?_) i
        · simp only [adj,pairExteriorSources_left,new]
          have J : Fin.castAdd 1 (Fin.castAdd 1 j)=Fin.castAdd 2 j := rfl
          rw [J,fourSource_left]
        · simp only [adj,pairExteriorSources_right,new]
          have J : Fin.castAdd 1 (Fin.natAdd 2 j)=Fin.natAdd 2 (0:Fin 2) := Fin.ext (by
            change 2+j.val=2;have G:=j.isLt;omega)
          rw [J,fourSource_right]
      · rw [boundarySources_new]
        unfold new
        have J : Fin.natAdd 3 i=Fin.natAdd 2 (1:Fin 2) := Fin.ext (by change 3+i.val=3;have H:=i.isLt;omega)
        rw [J,fourSource_right]
    intro i j
    simpa only [split,g] using rates i j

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
