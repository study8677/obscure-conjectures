def excluded(a,b):
 a,b=dict(a),dict(b)
 q=a.get(20,0);g=a.get(14,0);h=max(b);o=b.get(15,0);u=b.get(17,0)
 if q==0 and g<=35 and ((h<=15 and o<=12)or(h==17 and u<=1 and o<=1)):
  return True
 return q in (1,2,3,4) and g<=26 and h<=15 and o<=(12 if q<=2 else 2) and a.get(18,0)<=[47,32,17,17][q-1]
