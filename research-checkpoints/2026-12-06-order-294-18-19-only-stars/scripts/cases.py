def cases():
 L=[((6,)*5,((31,6),)),((8,),((1,8),))]
 for t in (6,7,8):
  L.append(((8,)*3,tuple([(1<<i,8-t)for i in range(3)if t<8]+[(7,t)])))
 for C in ((2,0,0,0),(1,1,0,0)):
  L.append(((8,)*4,tuple(sorted([(1<<i,a)for i,a in enumerate(C)if a]+[(15^(1<<i),a+2)for i,a in enumerate(C)]))))
 return L
