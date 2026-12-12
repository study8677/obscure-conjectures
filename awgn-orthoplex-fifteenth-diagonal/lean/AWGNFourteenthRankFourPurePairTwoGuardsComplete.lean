import AWGNPlaneTriangleAllGuardsNormalize
import AWGNFourteenthRankFourPurePairAllGuardsPlane
import AWGNFourteenthRankFourPureThenHeadGuardWithCoverGuardLine
import AWGNFourteenthRankFourMixedPairLoneGuardComplete
import AWGNFourteenthRankFourThreeCoversInitialBothGuards
import AWGNFourteenthRankFourPureThenHeadAllGuardsFullSpan
import AWGNFourteenthFourTailPureSecondaryNoTwoGuardsOutside
import AWGNContainedFullCircuitReindex
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

private theorem rank_four_pure_guard_remaining {q : Nat} (hq : q=3) (i j : Fin q) :
    ∃ k,k≠i ∧ k≠j := by
  subst q
  exact (by decide : ∀ i j : Fin 3,∃ k,k≠i ∧ k≠j) i j

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_pair_two_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j) (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨k,ki,kj⟩ := rank_four_pure_guard_remaining hq i j
  let I : Fin 1→Fin B.q := fun _=>k
  let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (I a)+1)) := fun a=>⟨0,a.succ⟩
  have Ii : Function.Injective I := fun _ _ _=>Subsingleton.elim _ _
  have rank := (B.three_tail_rank_exact count hq i j k ij (Ne.symm ki) (Ne.symm kj)).trans ha
  rcases B.rank_four_pure_pair_all_guards_plane i j ij I Ii (fun _=>ki) (fun _=>kj) pick (B.tail_independent k)
    P y yl K0 sp rank iz jz u up ab qg with win|⟨H,σ,ss,X,a,J,c,alo,ahi,Ji,cz,cp,bal,ind,ext,full⟩
  · exact Or.inl (by simpa only [hb,show 2+(2+f)-2=2+f by omega] using win)
  · let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases
        (Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)) (Fin.addCases (fun d=>v (B.D d)) y)
    let w : Fin (2+(B.b+f))→R := Fin.addCases
        (Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight))
        (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    let T : Fin 4→Fin (2+(B.b+f)) := Fin.castLE (by omega)
    let G (d : Fin B.b) := Fin.natAdd 2 (Fin.castAdd f d)
    let d : Fin B.b := Fin.cast hb.symm 0
    let e : Fin B.b := Fin.cast hb.symm 1
    have ed : e≠d := fun h=>(by decide : (1:Fin 2)≠0)
      (Fin.ext (congrArg (fun a : Fin B.b=>a.val) h))
    have dcase x : x=d ∨ x=e := by
      rcases (by decide : ∀ w : Fin 2,w=0∨w=1) (Fin.cast hb x) with left|right
      · exact Or.inl (Fin.ext (congrArg (fun a : Fin 2=>a.val) left))
      · exact Or.inr (Fin.ext (congrArg (fun a : Fin 2=>a.val) right))
    have t0 : T 0=Fin.castAdd (B.b+f) (0:Fin 2) := rfl
    have t1 : T 1=Fin.castAdd (B.b+f) (1:Fin 2) := rfl
    have t2 : T 2=G d := rfl
    have t3 : T 3=G e := rfl
    have tv0 : V (T 0)=X.val := by rw [t0];rfl
    have tv1 : V (T 1)=(P.cov k).pk.val := by rw [t1];rfl
    have tv2 : V (T 2)=v (B.D d) := by simp only [t2,G,V,Fin.addCases_right,Fin.addCases_left]
    have tv3 : V (T 3)=v (B.D e) := by simp only [t3,G,V,Fin.addCases_right,Fin.addCases_left]
    have tw0 : w (T 0)=X.weight := by rw [t0];rfl
    have tw1 : w (T 1)=(P.cov k).pk.weight := by rw [t1];rfl
    have Ti {a b : Fin 4} (eq : T a=T b) : a=b :=
      Fin.ext (congrArg (fun a : Fin (2+(B.b+f))=>a.val) eq)
    have Tne {a b} (ne : a≠b) : T a≠T b := fun eq=>ne (Ti eq)
    let Y (b : Fin f) := Fin.natAdd 2 (Fin.natAdd B.b b)
    have tvf b : V (Y b)=y b := by simp only [Y,V,Fin.addCases_right]
    have fne (b : Fin f) (a : Fin 4) : Y b≠T a := by
      intro eq
      have ev := congrArg (fun a : Fin (2+(B.b+f))=>a.val) eq
      change 2+(B.b+b.val)=a.val at ev
      have lt := a.isLt
      omega
    have split j : w j=0→∃ t:Fin 4,j=T t := by
      refine Fin.addCases (motive:=fun j=>w j=0→∃ t:Fin 4,j=T t) ?_ ?_ j
      · exact fun a _=>⟨Fin.castLE (by decide : 2≤4) a,rfl⟩
      · intro a
        refine Fin.addCases (motive:=fun a=>w (Fin.natAdd 2 a)=0→∃ t : Fin 4,Fin.natAdd 2 a=T t) ?_ ?_ a
        · intro b _
          rcases dcase b with rfl|rfl
          · exact ⟨2,t2.symm⟩
          · exact ⟨3,t3.symm⟩
        · intro a h
          have no : (1:R)=0 := by simpa only [w,Fin.addCases_right] using h
          grind only
    have arc : a=1∨a=2 := by omega
    rcases arc with rfl|rfl
    · obtain ⟨p,pe⟩ := split (J 0) (cz 0)
      obtain ⟨q,qe⟩ := split (J 1) (cz 1)
      have pq : p≠q := fun e=>(by decide : (0:Fin 2)≠1) (Ji (pe.trans ((congrArg T e).trans qe.symm)))
      have pw : w (T p)=0 := pe ▸ cz 0
      have qw : w (T q)=0 := qe ▸ cz 1
      obtain ⟨ρ,ρp,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (J a)) c cp bal
      have rel0 b : V (T p) b+ρ*V (T q) b=0 := by simpa only [pe,qe] using rel b
      have rel1 : ∃ r:R,0<r ∧ ∀ a,V (T q) a+r*V (T p) a=0 := by
        let r := (1:R)/ρ
        have rp := inverse_positive_of_positive ρ ρp
        have rn : ρ≠0 := by grind only
        have ru : r*ρ=1 := AwgnFieldToolkit.div_mul_cancel rn
        exact ⟨r,rp,fun b=>by have mul:=congrArg (fun x:R=>r*x) (rel0 b);grind only⟩
      have ext0 j (jp : j≠T p) (jq : j≠T q) :
          dot (V (T p)) (V j)=0 ∧ dot (V (T q)) (V j)=0 := by
        have ne a : J a≠j := by
          rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
          · exact fun e=>jp (e.symm.trans pe)
          · exact fun e=>jq (e.symm.trans qe)
        exact ⟨by simpa only [pe] using ext j ne 0,by simpa only [qe] using ext j ne 1⟩
      have orient (a b : Fin 4) (hit : (p=a ∧ q=b)∨(p=b ∧ q=a)) :
          w (T a)=0 ∧ w (T b)=0 ∧
          (∃ r:R,0<r ∧ ∀ t,V (T a) t+r*V (T b) t=0) ∧
          (∀ j,j≠T a→j≠T b→dot (V (T a)) (V j)=0 ∧ dot (V (T b)) (V j)=0) := by
        rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨pw,qw,⟨ρ,ρp,rel0⟩,ext0⟩
        · exact ⟨qw,pw,rel1,fun j ja jb=>⟨(ext0 j jb ja).2,(ext0 j jb ja).1⟩⟩
      have sort : ∀ p q : Fin 4,p≠q →
        ((p=0∧q=1)∨(p=1∧q=0)) ∨ ((p=0∧q=2)∨(p=2∧q=0)) ∨
        ((p=0∧q=3)∨(p=3∧q=0)) ∨ ((p=1∧q=2)∨(p=2∧q=1)) ∨
        ((p=1∧q=3)∨(p=3∧q=1)) ∨ ((p=2∧q=3)∨(p=3∧q=2)) := by decide
      rcases sort p q pq with h01|h02|h03|h12|h13|h23
      · obtain ⟨_,wk,_,ex⟩ := orient 0 1 h01
        have kg g : dot (P.cov k).pk.val (v (B.D g))=0 := by
          rcases dcase g with rfl|rfl
          · simpa only [tv1,tv2] using (ex (T 2) (Tne (by decide)) (Tne (by decide))).2
          · simpa only [tv1,tv3] using (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
        exact (B.four_tail_two_orthogonal_covers_no_two_exterior_guards ha hb P y yl j k jz
          (tw1 ▸ wk) (H.pOther 0 k ki kj) qg kg).elim
      · obtain ⟨w0,_,⟨t,tp,rel⟩,ex⟩ := orient 0 2 h02
        simp only [tw0] at w0
        simp only [tv0,tv2] at rel
        have gk : dot (v (B.D d)) (P.cov k).pk.val=0 := by
          simpa only [tv2,tv1] using (ex (T 1) (Tne (by decide)) (Tne (by decide))).2
        have gg : dot (v (B.D d)) (v (B.D e))=0 := by
          simpa only [tv2,tv3] using (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
        have gy a : dot (v (B.D d)) (y a)=0 := by
          have hh : dot (V (T 2)) (V (Y a))=0 := (ex (Y a) (fne a 0) (fne a 2)).2
          rwa [tv2,tvf] at hh
        apply Or.inr
        rcases B.rank_four_pure_then_head_guard_with_cover_guard_line i j k ki kj d e ed
          P K0 sp y yl rank H σ ss X w0 t tp rel iz jz u up ab qg gk gg gy with w3|w2|wM
        · exact Or.inl w3
        · exact Or.inr (Or.inl w2)
        · exact Or.inr (Or.inr wM)
      · obtain ⟨w0,_,⟨t,tp,rel⟩,ex⟩ := orient 0 3 h03
        simp only [tw0] at w0
        simp only [tv0,tv3] at rel
        have gk : dot (v (B.D e)) (P.cov k).pk.val=0 := by
          simpa only [tv3,tv1] using (ex (T 1) (Tne (by decide)) (Tne (by decide))).2
        have gg : dot (v (B.D e)) (v (B.D d))=0 := by
          simpa only [tv3,tv2] using (ex (T 2) (Tne (by decide)) (Tne (by decide))).2
        have gy a : dot (v (B.D e)) (y a)=0 := by
          have hh : dot (V (T 3)) (V (Y a))=0 := (ex (Y a) (fne a 0) (fne a 3)).2
          rwa [tv3,tvf] at hh
        apply Or.inr
        rcases B.rank_four_pure_then_head_guard_with_cover_guard_line i j k ki kj e d (Ne.symm ed)
          P K0 sp y yl rank H σ ss X w0 t tp rel iz jz u up ab qg gk gg gy with w3|w2|wM
        · exact Or.inl w3
        · exact Or.inr (Or.inl w2)
        · exact Or.inr (Or.inr wM)
      · obtain ⟨wk,_,⟨t,tp,rel⟩,ex⟩ := orient 1 2 h12
        simp only [tw1] at wk
        simp only [tv1,tv2] at rel
        have gg : dot (v (B.D d)) (v (B.D e))=0 := by
          simpa only [tv2,tv3] using (ex (T 3) (Tne (by decide)) (Tne (by decide))).2
        rcases B.rank_four_mixed_pair_lone_guard_complete k d e ed hq ha count P y yl K0 sp wk t tp rel gg with w4|w3|w2|wM
        · exact Or.inl w4
        · exact Or.inr (Or.inl w3)
        · exact Or.inr (Or.inr (Or.inl w2))
        · exact Or.inr (Or.inr (Or.inr wM))
      · obtain ⟨wk,_,⟨t,tp,rel⟩,ex⟩ := orient 1 3 h13
        simp only [tw1] at wk
        simp only [tv1,tv3] at rel
        have gg : dot (v (B.D e)) (v (B.D d))=0 := by
          simpa only [tv3,tv2] using (ex (T 2) (Tne (by decide)) (Tne (by decide))).2
        rcases B.rank_four_mixed_pair_lone_guard_complete k e d (Ne.symm ed) hq ha count P y yl K0 sp wk t tp rel gg with w4|w3|w2|wM
        · exact Or.inl w4
        · exact Or.inr (Or.inl w3)
        · exact Or.inr (Or.inr (Or.inl w2))
        · exact Or.inr (Or.inr (Or.inr wM))
      · obtain ⟨_,_,⟨t,tp,rel⟩,_⟩ := orient 2 3 h23
        have bal a : v (B.D d) a+t*v (B.D e) a=0 := by simpa only [tv2,tv3] using rel a
        let I : Fin 2→Fin B.b := Fin.cases d (fun _ : Fin 1=>e)
        have Ii : Function.Injective I := twoRetainedOwners_injective (Ne.symm ed)
        have Ie := independent_injective_owner_subframe (fun a=>v (B.D a)) B.dd I Ii
        let c : Fin 2→R := Fin.cases 1 (fun _ : Fin 1=>t)
        have ce j : coordinates (fun a=>v (B.D (I a))) c j=0 := by
          change AwgnFieldProjection.finSum (fun a=>c a*v (B.D (I a)) j)=0
          rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
            AwgnFieldToolkit.add_zero]
          change (1:R)*v (B.D d) j+t*v (B.D e) j=0
          simpa only [Lean.Grind.Semiring.one_mul] using bal j
        have no := Ie c ce 0
        change (1:R)=0 at no
        grind only
    · have td (d : Fin 2) : V (T (Fin.natAdd 2 d))=v (B.D (Fin.cast hb.symm d)) := by
        rcases (by decide : ∀ d : Fin 2,d=0∨d=1) d with rfl|rfl
        · exact tv2
        · exact tv3
      have gw (z : Fin 2) : w (T (Fin.natAdd 2 z))=0 := by
        rcases (by decide : ∀ z : Fin 2,z=0∨z=1) z with rfl|rfl
        · change w (T 2)=0
          simp only [t2,G,w,Fin.addCases_right,Fin.addCases_left]
        · change w (T 3)=0
          simp only [t3,G,w,Fin.addCases_right,Fin.addCases_left]
      have hits (z : Fin 2) : ∃ a,J a=T (Fin.natAdd 2 z) := by
        classical
        by_cases yes : ∃ a,J a=T (Fin.natAdd 2 z)
        · exact yes
        · have p := (full rfl _ (fun a h=>yes ⟨a,h⟩)).1
          change 0<w (T (Fin.natAdd 2 z)) at p
          rw [gw] at p
          grind only
      have vanish a : y a=(fun _=>0) := by
        have no t : J t≠Y a := by
          obtain ⟨b,be⟩ := split _ (cz t)
          exact fun p=>fne a b (p.symm.trans be)
        have v := (full rfl _ no).2
        change V (Y a)=(fun _=>0) at v
        rwa [tvf] at v
      obtain ⟨t,⟨a,ae⟩,no,c',cp',anti⟩ := plane_triangle_all_guards_normalize hb V T
        (fun _ _ h=>Ti h) (fun d=>v (B.D d)) td J Ji c cp bal ind (fun a=>split _ (cz a)) hits
      rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
      · have xz : X.weight=0 := by
          have h : w (T 0)=0 := ae ▸ cz a
          rwa [tw0] at h
        have xeq : X.val=(fun a=> -(coordinates (fun d=>v (B.D d)) c' a)) := by
          change V (T 0)=(fun a=> -(coordinates (fun d=>v (B.D d)) c' a)) at anti
          rwa [tv0] at anti
        have other := full rfl (T 1) no
        have kp : 0<(P.cov k).pk.weight := by
          have h : 0<w (T 1) := other.1
          rwa [tw1] at h
        have kv : (P.cov k).pk.val=(fun _=>0) := by
          have h : V (T 1)=(fun _=>0) := other.2
          rwa [tv1] at h
        exact Or.inr (Or.inr (Or.inl (B.rank_four_pure_then_head_all_guards_full_span i j k ki kj hb
          P K0 sp y yl rank H σ ss X xz c' cp' xeq qg kp kv vanish)))
      · have kz : (P.cov k).pk.weight=0 := by
          have h : w (T 1)=0 := ae ▸ cz a
          rwa [tw1] at h
        have keq : (P.cov k).pk.val=(fun a=> -(coordinates (fun d=>v (B.D d)) c' a)) := by
          change V (T 1)=(fun a=> -(coordinates (fun d=>v (B.D d)) c' a)) at anti
          rwa [tv1] at anti
        rcases B.rank_four_three_covers_initial_both_guards hq hb ha count k P K0 sp y yl kz c' cp' keq with w3|wM
        · exact Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using w3))
        · exact Or.inr (Or.inr (Or.inr wM))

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
