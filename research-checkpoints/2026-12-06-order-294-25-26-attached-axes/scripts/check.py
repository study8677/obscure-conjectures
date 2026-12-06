J=16
for p in range(1,J//2):
 ports=J-2*p
 extra=12-(1+p+ports)
 if extra<0:
  print(p,ports,extra,'known axes exceed twelve')
 elif extra==0:
  print(p,ports,extra,'no new host for any port')
 else:
  required=28-2-20
  port_host_cap=ports+2*(extra-1)
  assert port_host_cap<required
  print(p,ports,extra,f'new host weight {port_host_cap} < {required}')
assert 28-2-2>20
