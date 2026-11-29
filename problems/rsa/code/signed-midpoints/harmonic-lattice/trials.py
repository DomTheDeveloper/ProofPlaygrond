"""Same polynomial tests for every product. Optional separate rounded-reading experiment."""
import argparse
import json
from math import isqrt
from pathlib import Path
from geometry import Decoder
from higher_lattice import certificate, verify


def polynomial_records(products, measurements=None, m=2):
    radius_bits={2:408,3:437}[m]
    samples={2:205,3:195}[m]
    X=1<<radius_bits
    out={}
    for key,raw in products.items():
        n=int(raw); root=isqrt(n-1)+1; upper=(1<<1024)-1
        if measurements is None:
            centers={'midpoint':(root+upper)//2,'upper_edge':upper-X}
        else:
            decoder=Decoder(n)
            for reading in measurements[key][:samples]:
                decoder.consume(reading)
            centers={'from_rounded_readings':decoder.center_row()}
        out[key]={}
        for name,t in centers.items():
            polys,divisors=certificate(n,t,X,m)
            out[key][name]={'center':str(t),'radius_bits':radius_bits,'m':m,
                            'polynomials':[[str(c) for c in poly] for poly in polys],
                            'divisors':[str(p) for p in divisors]}
    return out


def review(products,records,measurements=None):
    if products.keys()!=records.keys():
        raise ValueError('Certificate list does not match product list')
    for key,rows in records.items():
        n=int(products[key]); upper=(1<<1024)-1
        for name,item in rows.items():
            m=item['m']; radius=1<<item['radius_bits']; t=int(item['center'])
            if name=='midpoint':
                assert t==(isqrt(n-1)+1+upper)//2
            elif name=='upper_edge':
                assert t==upper-radius
            else:
                assert name=='from_rounded_readings' and measurements is not None
                decoder=Decoder(n)
                for reading in measurements[key][:{2:205,3:195}[m]]:
                    decoder.consume(reading)
                assert t==decoder.center_row()
            polys=[list(map(int,p)) for p in item['polynomials']]
            assert verify(n,t,radius,m,polys)==list(map(int,item['divisors']))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('products',type=Path)
    p.add_argument('output',type=Path)
    p.add_argument('--readings',type=Path)
    p.add_argument('--m',type=int,choices=[2,3],default=2)
    p.add_argument('--verify',action='store_true')
    args=p.parse_args(); rows=json.loads(args.products.read_text())
    measurements=json.loads(args.readings.read_text()) if args.readings else None
    if args.verify:
        review(rows,json.loads(args.output.read_text()),measurements)
    else:
        results=polynomial_records(rows,measurements,args.m)
        review(rows,results,measurements)
        args.output.write_text(json.dumps(results,indent=2)+'\n')
