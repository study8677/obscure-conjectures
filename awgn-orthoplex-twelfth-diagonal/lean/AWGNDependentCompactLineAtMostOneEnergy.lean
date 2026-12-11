import AWGNCompactLineAtMostOneEnergy
import AWGNDependentSelectedMacroEnergy
import AWGNPlanarGeneralSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 7500000 in
theorem compact_line_at_most_one_divergence_energy_dependent {m d k n : Nat} (a : Fin n→Nat) (ap : ∀ i,0<a i) (nk : n=k+1) (kp : 0<k)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : (i : Fin n)→Fin (a i)→CentroidBlock m) (rt : CentroidBlock m→Fin n)
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→(i : Fin n)→Fin (a i)→R) (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (K s : R) (s0 : 0≤s) (u : Fin n→R)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let M := fun t (i : Fin n)=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) →
    ((∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (s*u i*u j)) ∨
     (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (M t i) (M t j)) h)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro M cap route
  let I := List.finRange n
  have count (P : List (Fin n×Fin n)) (h : 2*P.length+k=k*k) :
      4*((k:R)*(k:R)-(k:R))≤8*(P.length:R) := by
    have E := congrArg (fun n:Nat=>(n:R)) h
    have two : ((2:Nat):R)=(2:R) := rfl
    simp only [natr_add,natr_mul,two] at E
    grind only
  rcases route with lim|⟨b,lim⟩
  · let S := fun (e : Fin n×Fin n)=>s*u e.1*u e.2
    have lc : 2≤I.length := by simp [I];omega
    have Sb i j (ne : i≠j) : S (i,j)≤K :=
      limit_preserves_le _ _ _ _ (lim i j ne) (limit_const K) ⟨0,fun t _=>cap i j ne t⟩
    obtain ⟨P,sz,mm,pd,vl⟩ := pairs_rank_one_scores u (fun i j=>S (i,j)) I (List.nodup_finRange _) lc
      s K 0 0 s0 (by grind only) (by grind only) (fun i _ j _ _=>by dsimp [S];grind only)
      (fun i _ j _ ne=>Sb i j ne)
    have H : 2*P.length+k=k*k := by simpa [I,nk] using sz
    apply selected_weighted_macro_pairs_lower_dependent a ap C full reg ho X hX T src rt ret mem w w0 w1 P pd
      (fun e h=>(mm e h).2.2) (count P H) S (by change 0≤(P.map S).foldr (·+·) 0;grind only) φ φ0 φ1
    exact fun e h=>lim _ _ (mm e h).2.2
  · let D := I.erase b
    let P := withinList D
    have bI : b∈I := List.mem_finRange b
    have Dn : D.Nodup := (List.nodup_cons.mp ((List.perm_cons_erase bI).nodup (List.nodup_finRange n))).2
    have Dz : b∉D := (List.nodup_cons.mp ((List.perm_cons_erase bI).nodup (List.nodup_finRange n))).1
    have Dl : D.length=k := by
      have lp := List.length_erase_of_mem bI
      change D.length=_
      simp [D,I,nk]
    have H : 2*P.length+k=k*k := by simpa only [Dl] using within_list_count D
    have ne e (he : e∈P) : e.1≠e.2 := (within_pair_mem D e he).2.2 Dn
    have each e (he : e∈P) : ∃ h:R,0≤h ∧ RealConverges (fun t=>dot (M t e.1) (M t e.2)) h := by
      obtain ⟨a,b',_⟩ := within_pair_mem D e he
      exact lim _ _ (fun h=>Dz (h ▸ a)) (fun h=>Dz (h ▸ b')) (ne e he)
    let V := fun e=>if he : e∈P then Classical.choose (each e he) else 0
    have pos e (he : e∈P) : 0≤V e := by simpa only [V,dite_eq_left he] using (Classical.choose_spec (each e he)).1
    have fold : 0≤realListSum P V := by
      change 0≤(P.map V).foldr (·+·) 0
      have sumL : ∀ D : List (Fin n×Fin n),(∀ e∈D,0≤V e)→0≤(D.map V).foldr (·+·) 0 := by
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
    apply selected_weighted_macro_pairs_lower_dependent a ap C full reg ho X hX T src rt ret mem w w0 w1 P
      (within_oriented_unique D Dn) ne (count P H) V fold φ φ0 φ1
    intro e h
    simpa only [V,dite_eq_left h] using (Classical.choose_spec (each e h)).2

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
