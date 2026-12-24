/* Sequential composition of MiPROOF v1 modules with a common starting state.
   Leave the snapshot untouched. Reuse scratch slots between modules, rebase
   fresh symbols, and publish each last theorem in a reserved output slot.
   The final checker still sees a single ordinary proof with no imports. */
#include "proof-stream.h"
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

static FILE *out;
static uint64_t count, frontier, first, offset, steps;
static const unsigned arity[]={0,1,5,3,3,2,5,5};

static void check(bool ok) {
    if (!ok) { fprintf(stderr,"malformed module or proof write failure\n"); exit(1); }
}
static void emit(unsigned op, uint64_t *a) {
    check(proof_stream_write(out,op,a,arity[op]));
    ++steps;
}
static void module(const char *file, uint64_t dest) {
    FILE *f=fopen(file,"rb");
    check(f && proof_stream_header(f,false));
    /* Identity for snapshot reads, the zero equation for unread scratch. */
    size_t size=count;
    unsigned char *written=calloc(size,1);
    check(written!=NULL);
    uint64_t last=0, fresh=0, start=steps;
    for (;;) {
        int op=fgetc(f);
        if (!op) break;
        check(op>=PROOF_OPAQUE && op<=PROOF_SUB2);
        unsigned len=arity[op];
        uint64_t a[5];
        for(unsigned j=0;j<len;j++) check(proof_stream_read_number(f,a+j));
        if(op>=PROOF_SUB1) {
            for(unsigned j=0;j<4;j++) {
                uint64_t s=a[j];
                if(s<size && written[s]) a[j]+=first;
                else if(s>=count) a[j]=first-1;
            }
        } else {
            if(op<=PROOF_DEFINE) check(a[0]==frontier+(++fresh));
            for(unsigned j=0;j<len-(op!=PROOF_OPAQUE);j++) {
                check(a[j]<=frontier+fresh);
                if(a[j]>frontier) a[j]+=offset;
            }
        }
        if(op!=PROOF_OPAQUE) {
            uint64_t s=a[len-1];
            if(s>=size) {
                check(s<(SIZE_MAX-1)/2 && s<UINT64_MAX-first);
                size_t next=2*s+1;
                written=realloc(written,next);
                check(written!=NULL);
                memset(written+size,0,next-size);
                size=next;
            }
            written[s]=1;
            last=a[len-1]=first+s;
        }
        emit(op,a);
    }
    check(last && fgetc(f)==EOF && !ferror(f) && !fclose(f));
    /* Copy True = Q(X,Y) by the identity substitution. */
    emit(PROOF_SUB1,(uint64_t[]){last,count,count+1,count+2,dest});
    offset+=fresh;
    printf("%" PRIu64 " instructions plus export\n", steps-start-1);
    free(written);
}

int main(int argc,char **argv) {
    if(argc<6) return 1;
    frontier=strtoull(argv[1],NULL,10);
    count=strtoull(argv[2],NULL,10);
    /* Reserve the same output positions when comparing two derivations
       of the same leaves, even when some leaves follow by substitution. */
    int begin=4;
    uint64_t slots=(uint64_t)argc-4;
    if(!strcmp(argv[4],"--reserve")) {
        /* One producer suffices when every other leaf is a substitution. */
        check(argc>=7);
        char *end=NULL;
        slots=strtoull(argv[5],&end,10);
        begin=6;
        check(end && !*end && slots>=(uint64_t)(argc-begin));
    }
    check(count<=UINT64_MAX-132 && slots<=UINT64_MAX-132-count);
    first=count+slots+132;
    out=fopen(argv[3],"wb");
    check(out && proof_stream_header(out,true));
    emit(PROOF_REFL,(uint64_t[]){0,count});
    emit(PROOF_REFL,(uint64_t[]){1,count+1});
    emit(PROOF_REFL,(uint64_t[]){8,count+2});
    for(int i=begin;i<argc;i++) module(argv[i],count+3+(i-begin));
    /* Dedukti-lowered proof over the exported results follows here. */
    int byte;
    while((byte=getchar())!=EOF) check(fputc(byte,out)!=EOF);
    check(!ferror(stdin) && !fclose(out));
    return 0;
}
