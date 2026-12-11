import AWGNFourteenthPureGuardPlaneComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 38000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_retained_cover_two_guards_plane_complete_exact
    {m n f h a e : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (k i : Fin B.q) (ki : k≠i) (G : Fin 2→Fin B.b) (Gi : Function.Injective G)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : e+B.k k=5)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (kd : ∀ u a,B.A k u≠A a) (gd : ∀ u a,B.D (G u)≠A a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0) (er : ∀ a b,dot (E a) (v (B.A k b))=0)
    (ek : ∀ a,dot (E a) (P.cov k).pk.val=0) (eg : ∀ a b,dot (E a) (v (B.D (G b)))=0)
    (oldCross : ∀ {b e' : Nat} {M : Fin b→CentroidBlock m} {F : Fin e'→Fin (n+7)→R}
      (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M F)
      (η : Nat→Nat),StrictSteps η→∀ XX : HistoricalCompactOn Stage P.W0 ω v η,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (χ t)=Stage.σ (η t))→
        (∀ a b,A a≠M b)→∀ a,dot (E a) XX.val=0)
    (disjointTriangle : (P.cov k).pk.weight=0→(∀ a,y a=(fun _=>0))→
      ∀ u : Fin 2→R,(∀ a,0<u a)→
        (P.cov k).pk.val=(fun a=> -(coordinates (fun d=>v (B.D (G d))) u a)) →
        Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2))) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let I : Fin 1→Fin B.q := fun _=>k
  let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (I a)+1)) := fun a=>⟨0,a.succ⟩
  have Ii : Function.Injective I := fun _ _ _=>Subsingleton.elim _ _
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let Q := joinVectors E T
  have qi := AwgnFieldProjection.independent_orthogonal_join E T EI (B.tail_independent k)
    (fun a b=>er a b.succ)
  let geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wn U (um : U∈base) a : dot (P.W0 a) (v U)=0 := geo.2.1 _ um _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ um) a
  let gc := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using wn _ (B.am k b.succ) a) b
  have lift z (ex : ∀ a,dot (E a) z=0) (tx : ∀ a,dot (T a) z=0) a : dot (Q a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) z=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have ty a b : dot (T a) (y b)=0 :=
    by simpa only [T,Fin.addCases_right] using gc.2.1 a (Fin.natAdd B.q b)
  have tc a : dot (T a) (P.cov k).pk.val=0 :=
    by simpa only [T,Fin.addCases_left] using gc.2.1 a (Fin.castAdd f k)
  have qy a b : dot (Q a) (y b)=0 := lift _ (ey · b) (ty · b) a
  have qc a : dot (Q a) (P.cov k).pk.val=0 := lift _ ek tc a
  have qg' a b : dot (Q a) (v (B.D (G b)))=0 :=
    lift _ (eg · b) (fun a=>B.ed k a.succ (G b)) a
  rcases B.history_covers_plane_with_selected_guards I Ii pick P sp y yl rank L mem inj
    (fun _=>kd) fd G Gi gd qi qw qy (fun _=>qc) qg' with win|⟨δ,ds,Y,next⟩
  · exact Or.inl (by simpa only [show 2+(2+f)-2=2+f by omega] using win)
  · obtain ⟨a,J,c,lo,hi,Ji,z,cp,dep,ind,ort,full⟩ := next
    by_cases a1 : a=1
    · subst a
      let p : Fin 2→Fin (n+7)→R := Fin.cases Y.val (fun _ : Fin 1=>(P.cov k).pk.val)
      let w : Fin 2→R := Fin.cases Y.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
      let N₀ := joinVectors P.W0 Q
      have NI := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 qi qw
      have len : n+5=n+(e+B.k k) := by omega
      let N := fun a : Fin (n+5)=>N₀ (Fin.cast len a)
      have Ni := independent_rows_cast len N₀ NI
      have norm z (w : ∀ a,dot (P.W0 a) z=0) (q : ∀ a,dot (Q a) z=0) a : dot (N a) z=0 :=
        Fin.addCases (motive:=fun a=>dot (N₀ a) z=0)
          (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_left] using w a)
          (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_right] using q a) (Fin.cast len a)
      have ct b : dot (T b) Y.val=0 :=
        Y.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) kd (B.l k) (B.lp k) (B.lz k) b.succ
      have YN a : dot (N a) Y.val=0 := norm _ Y.orthW (lift _ Y.orthE ct) a
      have pN a b : dot (N a) (p b)=0 := Fin.cases (motive:=fun t=>dot (N a) (p t)=0) (YN a)
        (fun _=>norm _ (P.cov k).pk.Wval qc a) b
      have gN a b : dot (N a) (v (B.D (G b)))=0 := norm _ (wn _ (B.dm (G b))) (qg' · b) a
      have yn (z : Y.weight=0) : ∃ a,Y.val a≠0 := by
        classical
        apply Classical.byContradiction
        intro no
        have h : Y.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
        have e := Y.mass
        rw [z,h] at e
        simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at e
        grind only
      have pn t : w t=0→∃ a,p t a≠0 := Fin.cases (motive:=fun t=>w t=0→∃ a,p t a≠0)
        yn (fun _=>physical_covering_val_nonzero_of_weight_zero (P.cov k).pk) t
      have aligned := two_guard_plane_indexed_pair_kind N Ni p (fun b=>v (B.D (G b))) w y
        (independent_injective_owner_subframe _ B.dd G Gi) gN pN pn J Ji c cp z dep ort
      obtain ⟨t,z,tz,r',rp',ab,ep,gr,fy⟩ := aligned
      obtain ⟨z',zz⟩ := (by decide : ∀ z : Fin 2,∃ z',z'≠z) z
      have gne : G z'≠G z := fun e=>zz (Gi e)
      let M (b : Fin 2) := B.activatesOneSites k (G b)
      have apart (b : Fin 2) U (uk : ∀ a,U≠B.A k a) (ug : U≠B.D (G b)) c : U≠M b c :=
        Fin.addCases (motive:=fun c=>U≠M b c)
          (fun c=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk c)
          (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ug) c
      have old (b : Fin 2) a c : A a≠M b c :=
        apart b _ (fun t=>Ne.symm (kd t a)) (Ne.symm (gd b a)) c
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
      · rcases B.history_absorbs_guard_then_cover_guard_line k i ki (G z) (G z') gne
          P K0 sp y yl (by omega) L mem inj fd kd (gd z) (gd z') EI EW ey er ek
          (eg · z) (eg · z') δ ds Y tz r' rp' ab (ep 1 (by decide)) (gr z' zz) fy
          (fun Stage η es XX χ hs timing=>oldCross Stage η es XX (fun t=>δ (χ t))
            (strict_steps_compose_sequences δ χ ds hs) timing (old z')) with w|w|w
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr (Or.inl w))
        · exact Or.inr (Or.inr (Or.inr w))
      · rcases B.history_disjoint_cover_guard_with_spare_line_exact k i ki (G z) (G z') gne
          P K0 sp y yl (by omega) L mem inj fd kd (gd z) (gd z') EI EW ey er
          (eg · z) (eg · z') tz r' rp' ab (gr z' zz)
          (fun Stage η es XX χ hs timing=>oldCross Stage η es XX χ hs timing (old z))
          (fun Stage η es XX χ hs timing=>by
            let V := appendReservedOwner (M z) (B.D (G z'))
            have sep a b : A a≠V b := Fin.addCases (motive:=fun b=>A a≠V b)
              (fun b=>by simpa only [V,append_reserved_owner_left] using old z a b)
              (fun _=>by simpa only [V,append_reserved_owner_right] using Ne.symm (gd z' a)) b
            exact oldCross Stage η es XX χ hs timing sep) with w|w
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr (Or.inr w))
    · have a2 : a=2 := by omega
      subst a
      let M : Fin 2→Fin (n+7)→R := Fin.cases Y.val (fun _ : Fin 1=>(P.cov k).pk.val)
      let w : Fin 2→R := Fin.cases Y.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
      obtain ⟨a,az,ex,yz,q,qp,eq⟩ := two_entry_two_guard_plane_triangle M (fun a=>v (B.D (G a))) w y
        J Ji c cp z dep ind ort (full rfl)
      rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl (B.history_absorbs_selected_guards_one_retained_full_span
          k G Gi P K0 sp y yl (by omega) L mem inj fd kd gd EI EW er eg
          (ex 1 (by decide)).1 (ex 1 (by decide)).2 yz δ ds Y az q qp eq)))
      · rcases disjointTriangle az yz q qp eq with w|w|w
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr (Or.inl w))
        · exact Or.inr (Or.inr (Or.inr w))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
