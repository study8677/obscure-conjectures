import RootIntegerModularCalc
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local notation "𝟘" => (⟨0,0⟩ : Point R)
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

abbrev RootSparse := List (Int × Nat)

noncomputable def RootSparse.evalAt (x : Point R) : RootSparse→Point R
  | [] => 𝟘
  | (c,k)::p => scale (c:R) (x.cpow k) +ₚ evalAt x p

def RootSparse.neg (p : RootSparse) : RootSparse := p.map (fun (c,k)=>(-c,k))

def RootSparse.prod (p q : RootSparse) : RootSparse :=
  p.flatMap (fun (a,i)=>q.map (fun (b,j)=>(a*b,i+j)))

def RootSparse.coeffMod (n : Nat) (p : RootSparse) (i : Fin n) : Int :=
  p.foldr (fun (c,k) acc=>if k%n=i.val then c+acc else acc) 0

theorem RootSparse.eval_append (x : Point R) (p q : RootSparse) :
    (p++q : RootSparse).evalAt x=RootSparse.evalAt x p +ₚ q.evalAt x := by
  induction p with
  | nil => apply point_ext_rc <;> grind only [RootSparse.evalAt,Point.add]
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    simp only [List.cons_append,RootSparse.evalAt,ih]
    apply point_ext_rc <;> grind only [Point.add]

theorem RootSparse.eval_neg (x : Point R) (p : RootSparse) :
    p.neg.evalAt x=𝟘 -ₚ RootSparse.evalAt x p := by
  induction p with
  | nil => simp only [RootSparse.neg,List.map_nil,RootSparse.evalAt]; apply point_ext_rc <;> grind only [Point.sub]
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    simp only [RootSparse.neg,List.map_cons,RootSparse.evalAt] at ih ⊢
    rw [ih]
    apply point_ext_rc <;> grind only [Point.add,Point.sub,scale,Ring.intCast_neg]

theorem RootSparse.eval_monomial_mul (x : Point R) (c : Int) (k : Nat) (q : RootSparse) :
    RootSparse.evalAt x (q.map (fun (b,j)=>(c*b,k+j)))=scale (c:R) (x.cpow k) *ₚ q.evalAt x := by
  induction q with
  | nil => rw [List.map_nil,RootSparse.evalAt,turn_keeps_origin]
  | cons a q ih =>
    rcases a with ⟨b,j⟩
    simp only [List.map_cons,RootSparse.evalAt,ih,turn_distrib_add,turn_pows]
    apply point_ext_rc <;> grind only [turn,Point.cmul,scale,Point.add,Ring.intCast_mul]

theorem RootSparse.eval_prod (x : Point R) (p q : RootSparse) :
    (p.prod q).evalAt x=RootSparse.evalAt x p *ₚ q.evalAt x := by
  induction p with
  | nil => rw [RootSparse.prod,List.flatMap_nil,RootSparse.evalAt,rootTurn_comm,turn_keeps_origin]
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    simp only [RootSparse.prod,List.flatMap_cons,RootSparse.eval_append,RootSparse.eval_monomial_mul,
      RootSparse.evalAt] at ih ⊢
    rw [ih,rootTurn_comm (_ +ₚ _) _,turn_distrib_add,
      rootTurn_comm (q.evalAt x) (scale _ _),rootTurn_comm (q.evalAt x) (RootSparse.evalAt x p)]

theorem Polygon.root_integral_power {n} (P : Polygon n) (hn : 0<n) (j : Nat) :
    RootIntegral P (P.gen.cpow j) := by
  rw [←P.gen_pow_mod]
  exact .vertex ⟨j%n,Nat.mod_lt _ hn⟩

theorem RootSparse.integral_eval {n} (P : Polygon n) (hn : 0<n) (p : RootSparse) :
    RootIntegral P (RootSparse.evalAt P.gen p) := by
  induction p with
  | nil => exact .zero
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    rw [RootSparse.evalAt,←rootCast_times]
    exact .add ((RootIntegral.rootCast P hn c).mul (P.root_integral_power hn k)) ih

theorem RootSparse.eval_coeffMod_coord {n} (P : Polygon n) (hn : 0<n) (p : RootSparse) :
    (RootSparse.evalAt P.gen p).x=oddFinSum n (fun i=>(RootSparse.coeffMod n p i:R)*(P.vert i).x) ∧
    (RootSparse.evalAt P.gen p).y=oddFinSum n (fun i=>(RootSparse.coeffMod n p i:R)*(P.vert i).y) := by
  induction p with
  | nil =>
    have hx : oddFinSum n (fun i=>(RootSparse.coeffMod n [] i:R)*(P.vert i).x)=0 :=
      oddFinSum_zero _ (fun j=>by simp only [RootSparse.coeffMod,List.foldr_nil,Ring.intCast_zero];grind)
    have hy : oddFinSum n (fun i=>(RootSparse.coeffMod n [] i:R)*(P.vert i).y)=0 :=
      oddFinSum_zero _ (fun j=>by simp only [RootSparse.coeffMod,List.foldr_nil,Ring.intCast_zero];grind)
    exact ⟨hx.symm,hy.symm⟩
  | cons a p ih =>
    rcases a with ⟨c,k⟩
    let v : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
    have x : P.vert v=P.gen.cpow k := P.gen_pow_mod k
    have co (i : Fin n) : RootSparse.coeffMod n ((c,k)::p) i=
        (if v=i then c else 0)+RootSparse.coeffMod n p i := by
      by_cases e : v=i
      · have z := congrArg Fin.val e
        change k%n=i.val at z
        simp [RootSparse.coeffMod,e,z]
      · have z : k%n≠i.val := by
          intro q
          exact e (Fin.ext q)
        simp [RootSparse.coeffMod,e,z]
    have step (f : Fin n→R) : oddFinSum n (fun i=>(RootSparse.coeffMod n ((c,k)::p) i:R)*f i)=
        (c:R)*f v+oddFinSum n (fun i=>(RootSparse.coeffMod n p i:R)*f i) := by
      have q := oddFinSum_add (fun i=>if v=i then (c:R)*f i else 0)
        (fun i=>(RootSparse.coeffMod n p i:R)*f i)
      rw [oddFinSum_single] at q
      rw [q]
      apply oddFinSum_congr
      intro i
      rw [co]
      by_cases e : v=i <;> simp [e] <;> grind only
    constructor
    · rw [step,←ih.1,x]
      rfl
    · rw [step,←ih.2,x]
      rfl

theorem RootSparse.eval_coeffMod_divisible {n} (P : Polygon n) (hn : 0<n)
    (m : Int) (p : RootSparse) (dv : ∀ i, ∃ q : Int,RootSparse.coeffMod n p i=m*q) :
    RootDivisible P m (RootSparse.evalAt P.gen p) := by
  let q (i : Fin n) := Classical.choose (dv i)
  have e (i : Fin n) : RootSparse.coeffMod n p i=m*q i := Classical.choose_spec (dv i)
  let Q : RootSparse := List.ofFn (fun i : Fin n=>(q i,i.val))
  let z : Point R :=
    ⟨oddFinSum n (fun i=>(q i:R)*(P.vert i).x),oddFinSum n (fun i=>(q i:R)*(P.vert i).y)⟩
  have iso (f : Point R→R) (add : ∀ a b,f (a +ₚ b)=f a+f b)
      (sc : ∀ (t:R) a,f (scale t a)=t*f a) (zero : f 𝟘=0)
      (N : Nat) (c : Fin N→Int) (a : Fin N→Nat) :
      f (RootSparse.evalAt P.gen (List.ofFn (fun i=>(c i,a i)))) =
        oddFinSum N (fun i=>(c i:R)*f (P.gen.cpow (a i))) := by
    induction N with
    | zero => exact zero
    | succ N ih =>
      rw [List.ofFn_succ,RootSparse.evalAt,add,sc,ih,oddFinSum]
  have iQ : RootIntegral P (Q.evalAt P.gen) := Q.integral_eval P hn
  have eQ : Q.evalAt P.gen=z := by
    apply point_ext_rc
    · exact iso Point.x (by intros; rfl) (by intros; rfl) rfl n q (fun i=>i.val)
    · exact iso Point.y (by intros; rfl) (by intros; rfl) rfl n q (fun i=>i.val)
  refine ⟨z,eQ ▸ iQ,?_⟩
  obtain ⟨px,py⟩ := p.eval_coeffMod_coord P hn
  apply point_ext_rc
  · change _=(m:R)*oddFinSum n (fun i=>(q i:R)*(P.vert i).x)
    rw [px,oddFinSum_scalar]
    exact oddFinSum_congr (fun j=>by rw [e];grind only)
  · change _=(m:R)*oddFinSum n (fun i=>(q i:R)*(P.vert i).y)
    rw [py,oddFinSum_scalar]
    exact oddFinSum_congr (fun j=>by rw [e];grind only)

#print axioms RootSparse.eval_coeffMod_divisible
end A359AllOrder
