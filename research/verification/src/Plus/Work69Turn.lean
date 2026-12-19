import Plus.Work69Location
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

theorem spunGates (qs : List Box) : Net45.rotate (gate qs)=gate (qs.map turn) := by
  funext v d;apply propext
  have r (q : Box) : both q (undo v) (prev d) ↔ both (turn q) v d := by
    rw [spun,unspin,np]
  constructor
  · rintro ⟨q,m,h⟩
    exact ⟨turn q,List.mem_map_of_mem m,(r q).mp h⟩
  rintro ⟨p,m,h⟩
  obtain ⟨q,f,rfl⟩ := List.mem_map.mp m
  exact ⟨q,f,(r q).mpr h⟩

theorem turnDivision (r : Division (hex s) qs) : Division (hex s) (qs.map turn) := by
  have a := Few.rotate
  have eq : turn (hex s)=hex s := by simp [turn,hex]
  refine ⟨r.valid,?_,?_⟩
  · intro p m
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp m
    exact a.ok _ (r.ok _ n)
  intro t
  obtain ⟨u,e⟩ := a.cell t
  have d (l : List Box) : mass t (l.map turn)=mass u l := by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,mass,Box.ind,e,ih]
  have h := e (hex s)
  rw [eq] at h
  rw [d,r.cover];simp only [Box.ind,h]

theorem turnedPerfect (g : Dissection s k ps) : Dissection s k (ps.map turn) := by
  have u := moved Few.rotate (whole g)
  rw [show turn (hex s)=hex s by simp [turn,hex]] at u
  refine ⟨g.side,g.nontrivial,by simp [g.count],u.ok,u.cover,?_,u.unique⟩
  intro p m;rw [count_area _ (u.ok p m)]
  have := u.areas p m;unfold Junction.weight at this;grind

theorem OneSplit.rot (h : OneSplit ps qs) : OneSplit (ps.map turn) (qs.map turn) := by
  intro p m q n ne
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp n
  rcases h _ i _ j (fun t => ne (congrArg turn t)) with k|k
  · exact .inl (List.mem_map_of_mem k)
  exact .inr (List.mem_map_of_mem k)

end Floor69
