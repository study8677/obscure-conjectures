import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_cover_guard_triangle_with_retained {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (j k : Fin B.q) (jk : j≠k) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+B.k j)+B.k k=5)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ u l,B.A k u≠A l) (da : ∀ u,B.D d≠A u)
    (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (E a) (v (B.A k u))=0)
    (gE : ∀ a,dot (E a) (v (B.D d))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u : R) (rp : 0<r) (up : 0<u)
    (opp : X.val=(fun a=> -(r*(P.cov j).pk.val a+u*v (B.D d) a)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (jp : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (kp : ∀ a,dot (E a) (P.cov k).pk.val=0)
    (jkP : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (gkP : dot (v (B.D d)) (P.cov k).pk.val=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (gy : ∀ u,dot (v (B.D d)) (y u)=0) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let H := joinVectors E T
  let D : Fin 1→CentroidBlock m := fun _=>B.D d
  let C := (P.cov j).pk.val
  let Y := Fin.cases (motive:=fun _=>Fin (n+7)→R) C H
  let J := joinVectors Y (fun a=>v (D a))
  let G (z : Fin B.q) (a : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z a).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z a).2.1 0 (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have Hmix (z : Fin (n+7)→R) (ez : ∀ a,dot (E a) z=0) (tz : ∀ a,dot (T a) z=0) a : dot (H a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) z=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using ez a)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using tz a) a
  have JC a : dot (H a) C=0 := Hmix _ jp (fun a=>MC j a.succ j) a
  have JG a : dot (H a) (v (B.D d))=0 := Hmix _ gE (fun a=>B.ed j a.succ d) a
  have HI := AwgnFieldProjection.independent_orthogonal_join E T ei (B.tail_independent j) (fun a b=>jE a b.succ)
  have fi : CoordinateIndependent (Fin.cases C (Fin.cases (v (B.D d)) H)) :=
    independent_two_then_tail C (v (B.D d)) H ind HI
      (fun a=>(dot_comm _ _).trans (JC a)) (fun a=>(dot_comm _ _).trans (JG a))
  have ji : CoordinateIndependent J := by
    -- Place the two leading rays at the beginning and end of the same finite ordered frame.
    let N := Fin.cases (motive:=fun _=>Fin (n+7)→R) C (Fin.cases (v (B.D d)) H)
    have hh : CoordinateIndependent N := fi
    let pick : Fin ((e+B.k j+1)+1)→Fin ((e+B.k j)+1+1) :=
      Fin.addCases (motive:=fun _=>Fin ((e+B.k j)+1+1))
        (Fin.cases 0 (fun a=>a.succ.succ)) (fun _ : Fin 1=>1)
    have pinj : Function.Injective pick :=
      fin_join_injective_disjoint _ _
        (fun a b=>by
          refine Fin.cases (motive:=fun a=>∀ b,Fin.cases (motive:=fun _=>Fin ((e+B.k j)+1+1)) 0 (fun a=>a.succ.succ) a=
            Fin.cases 0 (fun a=>a.succ.succ) b→a=b) ?_ ?_ a b
          · intro b
            exact Fin.cases (motive:=fun b=> (0:Fin ((e+B.k j)+1+1))=Fin.cases 0 (fun a=>a.succ.succ) b→0=b)
              (fun _=>rfl) (fun _ eq=>False.elim (by have v:=congrArg Fin.val eq;simp at v)) b
          · intro a b
            exact Fin.cases (motive:=fun b=>a.succ.succ=Fin.cases 0 (fun a=>a.succ.succ) b→a.succ=b)
              (fun eq=>False.elim (by have v:=congrArg Fin.val eq;simp at v))
              (fun b eq=>Fin.ext (Nat.succ.inj (congrArg Fin.val eq))) b)
        (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>by
          refine Fin.cases (motive:=fun a=>Fin.cases (motive:=fun _=>Fin ((e+B.k j)+1+1)) 0 (fun a=>a.succ.succ) a≠1) ?_ ?_ a
          · intro eq;have v:=congrArg Fin.val eq;change 0=1 at v;omega
          · intro b eq;have v:=congrArg Fin.val eq;change b.val+1+1=1 at v;omega)
    have ee a : J a=N (pick a) := by
      refine Fin.addCases (motive:=fun a=>J a=N (pick a)) ?_ ?_ a
      · intro a
        rw [show pick (Fin.castAdd 1 a)=Fin.cases 0 (fun a=>a.succ.succ) a from Fin.addCases_left a]
        simp only [J,joinVectors,Fin.addCases_left]
        exact Fin.cases (motive:=fun a=>Y a=N (Fin.cases 0 (fun a=>a.succ.succ) a)) rfl (fun _=>rfl) a
      · intro a
        rw [show pick (Fin.natAdd (e+B.k j+1) a)=1 from Fin.addCases_right a]
        simp only [J,joinVectors,Fin.addCases_right,D]
        rfl
    rw [funext ee]
    exact independent_injective_owner_subframe N hh pick pinj
  have Jmix (z : Fin (n+7)→R) (cp : dot C z=0) (gp : dot (v (B.D d)) z=0)
      (hp : ∀ a,dot (H a) z=0) a : dot (J a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) z=0)
      (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd 1 a)) z=0)
        (by simpa only [J,Y,joinVectors,Fin.addCases_left,Fin.cases_zero] using cp)
        (fun a=>by simpa only [J,Y,joinVectors,Fin.addCases_left,Fin.cases_succ] using hp a) a)
      (fun _=>by simpa only [J,D,joinVectors,Fin.addCases_right] using gp) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans (Jmix _
    ((dot_comm _ _).trans ((P.cov j).pk.Wval a)) ((dot_comm _ _).trans (w _ (B.dm d) a))
    (Hmix _ (fun b=>(dot_comm _ _).trans (ew a b)) (fun b=>(dot_comm _ _).trans (w _ (B.am j b.succ) a))) b)
  have jy' a b : dot (J a) (y b)=0 := Jmix _ (jy b) (gy b)
    (Hmix _ (ey · b) (fun a=>MY j a.succ b)) a
  obtain ⟨rate⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun a b=>P.iv _ (B.am j a) b)
  have xn : ∃ i,X.val i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : X.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    have mz := X.mass
    rw [xz,z] at mz
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mz
    grind only
  have opp' : X.val=(fun a=> -(r*C a+coordinates (fun i=>v (D i)) (fun _=>u) a)) := by
    simpa only [C,D,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using opp
  obtain ⟨L'⟩ := historical_centered_head_guard_family_calibrated_stage_seven L σ ss X (P.cov j).pk rate
    Fin.succ (fun _=>rfl) ag (B.am j) ai (B.ai j) (fun a b=>Ne.symm (jd b a))
    D (fun _=>B.dm d) (fun _=>B.dz d) (fun _=>da) (fun _=>B.da d j)
    (fun _ _ _=>Subsingleton.elim _ _) 0 0 K0 sp P.WL P.iw P.iv
    r (fun _=>u) rp (fun _=>up) xz jz opp' xn ji jw
  let M := entryJoin3 A (B.A j) D
  have sep Z' (aa : ∀ a,Z'≠A a) (ja : ∀ a,Z'≠B.A j a) (da' : Z'≠B.D d) b : Z'≠M b := by
    refine Fin.addCases (motive:=fun b=>Z'≠M b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>Z'≠M (Fin.castAdd 1 b)) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using aa b
      · intro b;simpa only [M,entryJoin3_middle] using ja b
    · intro b;simpa only [M,D,entryJoin3_right] using da'
  have mg b : M b∈base := by
    refine Fin.addCases (motive:=fun b=>M b∈base) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>M (Fin.castAdd 1 b)∈base) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using ag b
      · intro b;simpa only [M,entryJoin3_middle] using B.am j b
    · intro b;simpa only [M,D,entryJoin3_right] using B.dm d
  have mi : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint _ _ ai (B.ai j) (fun a b=>Ne.symm (jd b a)))
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Fin.addCases
      (motive:=fun a=>Fin.addCases A (B.A j) a≠B.D d)
      (fun a=>by simpa only [Fin.addCases_left] using Ne.symm (da a))
      (fun a=>by simpa only [Fin.addCases_right] using Ne.symm (B.da d j a)) a)
  let I : Fin 1→Fin B.q := fun _=>k
  let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (I a)+1)) := fun a=>⟨0,a.succ⟩
  let Q := joinVectors J U
  have qu a b : dot (J a) (U b)=0 := Jmix _
    ((dot_comm _ _).trans (MC k b.succ j)) ((dot_comm _ _).trans (B.ed k b.succ d))
    (Hmix _ (fun a=>kE a b.succ) (fun a=>B.ao j k jk a.succ b.succ)) a
  have qi := AwgnFieldProjection.independent_orthogonal_join J U ji (B.tail_independent k) qu
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using jw a b)
    (fun b=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using w _ (B.am k b.succ) a) b
  have qy a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using jy' a b)
    (fun a=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using MY k a.succ b) a
  have qp (_ : Fin 1) a : dot (Q a) (P.cov k).pk.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) (P.cov k).pk.val=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using Jmix _ jkP gkP (Hmix _ kp (fun a=>MC j a.succ k)) a)
    (fun a=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using MC k a.succ k) a
  exact B.history_covers_full_span I (fun _ _ _=>Subsingleton.elim _ _) pick P sp y yl (by omega)
    L' mg mi (fun _ u=>sep _ (kd u) (B.dis k j (Ne.symm jk) u) (Ne.symm (B.da d k u)))
    (fun u=>sep _ (fd u) (B.fa u j) (Ne.symm (B.df d u))) qi qw qy qp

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
