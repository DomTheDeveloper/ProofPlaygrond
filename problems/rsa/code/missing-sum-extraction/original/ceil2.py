from math import log
def nfs_log2(bits):
    lnN=bits*log(2); c=(64/9)**(1/3)
    return c*(lnN**(1/3))*(log(lnN)**(2/3))/log(2)
print("CEILING: best achievable cost of the 3 strategies vs real state of the art (GNFS)")
print(f"  {'bits':>5} {'interval sieve':>16} {'CRT-class enum':>16} {'MITM mem/time':>14} {'GNFS (SOTA)':>14}")
for bits in [256,512,1024,2048]:
    print(f"  {bits:>5} {'2^%.0f'%(bits/2-3):>16} {'2^%.0f'%(0.41*bits-3.2):>16} {'2^%.0f'%((0.41*bits-3.2)/2):>14} {'2^%.0f'%nfs_log2(bits):>14}")
