import AWGNCompactRankOneFamilyRoutes
import AWGNEighthTwoPlaneSelector
import AWGNPlanarGeneralSelector
import AWGNCompactHalfplaneTerminalDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 7500000 in
theorem compact_line_limit_or_one_masked_target_edges {d k : Nat}
    (M : Nat→Fin (k+1)→Fin d→R) (K s : R) (s0 : 0≤s) (u : Fin (k+1)→R)
    (cap : ∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K)
    (route : (∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (s*u i*u j)) ∨
      (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (M t i) (M t j)) h))
    (kp : 0<k) : HasTargetDotEdges k M := by
  classical
  let I := List.finRange (k+1)
  have rows_len : I.length=k+1 := List.length_finRange
  rcases route with lim|⟨b,lim⟩
  · let S := fun (e : Fin (k+1)×Fin (k+1))=>s*u e.1*u e.2
    have lc : 2≤I.length := by simp [I];omega
    have Sb i j (ne : i≠j) : S (i,j)≤K :=
      limit_preserves_le _ _ _ _ (lim i j ne) (limit_const K) ⟨0,fun t _=>cap i j ne t⟩
    obtain ⟨P,sz,mm,pd,vl⟩ := pairs_rank_one_scores u (fun i j=>S (i,j)) I (List.nodup_finRange _) lc
      s K 0 0 s0 (by grind only) (by grind only) (fun i _ j _ _=>by dsimp [S];grind only)
      (fun i _ j _ ne=>Sb i j ne)
    have H : 2*P.length+k=k*k := by simpa only [rows_len,Nat.add_sub_cancel] using sz
    exact ⟨P,by rw [Nat.mul_sub_left_distrib,Nat.mul_one];omega,pd,
      (fun e h=>(mm e h).2.2),S,fun e h=>lim _ _ (mm e h).2.2,by change 0≤(P.map S).foldr (·+·) 0;grind only⟩
  · let D := I.erase b
    let P := withinList D
    have bI : b∈I := List.mem_finRange b
    have Dn : D.Nodup := (List.nodup_cons.mp ((List.perm_cons_erase bI).nodup (List.nodup_finRange (k+1)))).2
    have Dz : b∉D := (List.nodup_cons.mp ((List.perm_cons_erase bI).nodup (List.nodup_finRange (k+1)))).1
    have Dl : D.length=k := by
      have lp := List.length_erase_of_mem bI
      change D.length=_
      rw [lp,rows_len];omega
    have H : 2*P.length+k=k*k := by simpa only [Dl] using within_list_count D
    have ne e (he : e∈P) : e.1≠e.2 := (within_pair_mem D e he).2.2 Dn
    have each e (he : e∈P) : ∃ h:R,0≤h ∧ RealConverges (fun t=>dot (M t e.1) (M t e.2)) h := by
      obtain ⟨a,b',_⟩ := within_pair_mem D e he
      exact lim _ _ (fun h=>Dz (h ▸ a)) (fun h=>Dz (h ▸ b')) (ne e he)
    let V := fun e=>if he : e∈P then Classical.choose (each e he) else 0
    have pos e (he : e∈P) : 0≤V e := by simpa only [V,dite_eq_left he] using (Classical.choose_spec (each e he)).1
    have fold : 0≤realListSum P V := by
      change 0≤(P.map V).foldr (·+·) 0
      have sumL : ∀ D : List (Fin (k+1)×Fin (k+1)),(∀ e∈D,0≤V e)→0≤(D.map V).foldr (·+·) 0 := by
        intro D
        induction D with
        | nil => exact fun _=>AwgnFieldToolkit.le_refl
        | cons e D ih =>
          intro H
          have X := H e (by simp)
          have Y := ih (fun j h=>H j (List.mem_cons_of_mem _ h))
          simp only [List.map_cons,List.foldr_cons]
          grind only
      exact sumL P pos
    refine ⟨P,by rw [Nat.mul_sub_left_distrib,Nat.mul_one];omega,
      within_oriented_unique D Dn,ne,V,?_,fold⟩
    intro e h
    simpa only [V,dite_eq_left h] using (Classical.choose_spec (each e h)).2

theorem only_first_compact_macro_may_diverge_line_targets {d k : Nat}
    (Raw Pr : Nat→Fin (k+1)→Fin d→R) (K : R)
    (s : Nat→Fin (k+1)→R) (g c : Fin (k+1)→R)
    (x : Fin d→R) (xp : 0<dot x x) (kp : 0<k)
    (p : ∀ t i,0<s t i) (g0 : ∀ i,0≤g i)
    (one : ∀ i : Fin k,0<g i.succ) (c0 : g 0=0→c 0≠0)
    (gL : ∀ i,RealConverges (fun t=>s t i) (g i))
    (vL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (c i*x j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) :
    HasTargetDotEdges k Raw := by
  have z i : g i=0→c i≠0 := Fin.cases (motive:=fun i=>g i=0→c i≠0) c0
    (fun j h=>False.elim (by have H:=one j;grind only)) i
  have cap i j (ne : i≠j) := (rel i j ne).1
  rcases compact_rank_one_family_routes Raw Pr K s g c x xp p g0 z gL vL rel with B | A | ⟨i,j,ij,iz,jz,_,_⟩
  · exact compact_line_limit_or_one_masked_target_edges Raw K (dot x x) (AwgnFieldToolkit.le_of_lt xp)
      (fun i=>c i/g i) cap (Or.inl B.2) kp
  · obtain ⟨i,_,_,h⟩ := A
    exact compact_line_limit_or_one_masked_target_edges Raw K 0 AwgnFieldToolkit.le_refl
      (fun _=>0) cap (Or.inr ⟨i,h⟩) kp
  · have Z i : g i=0→i=0 := Fin.cases (motive:=fun i=>g i=0→i=0)
      (fun _=>rfl) (fun j h=>False.elim (by have H:=one j;grind only)) i
    exact False.elim (ij ((Z i iz).trans (Z j jz).symm))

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
